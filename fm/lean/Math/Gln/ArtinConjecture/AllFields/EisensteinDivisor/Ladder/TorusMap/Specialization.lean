import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.AtInitialPoint
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} {X ι : Type} [CommRing X] [Fintype ι]
namespace Tr

theorem ev_map (P : GPt F (n + 1) X) (f : X →+* R) (G : Coef p n) : f (Coef.ev P G) = Coef.ev (P.map f) G := by
  refine RingHom.congr_fun (f := f.comp (Coef.ev P)) (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) G
  rintro (j | a) <;> simp [Coef.ev, apply_dite f]

theorem exists_hom [CA.IsCNL R] [Algebra O R] {b : Frame F} (𝒜 : Base O n b S) {P : GPt F n R} (h : IsLocPt b S P) :
    ∃ y : 𝒜.A →ₐ[O] R, IsLocalHom y.toRingHom ∧ 𝒜.P.map y.toRingHom = P := by
  obtain ⟨f, _, rfl⟩ := h.exists_hom
  obtain ⟨y, e, -⟩ := 𝒜.existsUnique_hom f
  replace e : y.toRingHom.comp 𝒜.ι = f := RingHom.ext e
  refine ⟨y, ((local_hom_TFAE _).out 1 3).2 ?_, e ▸ rfl⟩
  rw [← 𝒜.max, Ideal.map_map, e, ringJacobson_eq_maximalIdeal]
  exact map_maximalIdeal_le f

variable (H : Hyp Th n) (σ : Site Th n A S)
include H σ

theorem ih : Th.IsGalois S n := H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl

theorem spec [CA.IsCNL R] [IsLocalRing X] {f : σ.𝒜.A →+* R} {x : Pt O (S.Tor (n + 2)) X} {j : X →+* R} [IsLocalHom j] (on : Th.IsPointOfSheet x)
    (s : σ.𝒜.AtSeed f (x.map j)) {a} (ha : a ∈ S.U₀) (un : IsUnit ((σ.𝒜.P.map f).lastTriple S a)) {φ : ι → Fam F O n} (le : T ≤ S)
    (ok : ∀ i, Fam.Ok Th (φ i) T S) (ord : ∀ i, σ.Ord m (φ i)) :
    ∃ f₀ : ι → X, (∀ i, φ i S X x = x (S.u O _ a) ^ m * f₀ i) ∧ ∀ {c G e r}, Mode Th n c → σ.IsSym e c (σ.form m G φ) r →
      (p ^ e * c : R) ∣ (∑ i, f (Coef.ev σ.𝒜.P (G i)) * j (f₀ i)) * (σ.𝒜.P.map f).lastTriple S a ^ m - p ^ e * f r := by
  have rd := σ.Γ.ready
  obtain ⟨L⟩ := σ.Γ.nonempty_link H.one (ih H σ) on s
  obtain ⟨t, dv⟩ := L.u_dvd H.one (x.centre_map j ▸ (s.isT_iff rd ha.1).2 un)
  have br : IsUnit (σ.Γ.diamondElement₂ a) := (σ.Γ.atSeed.isT_iff rd ha.1).1 (by rwa [Pt.centre_map])
  obtain ⟨γ, hγ⟩ : σ.t ∣ σ.Γ.u a := by
    rw [← Ideal.mem_span_singleton, GenericLocalData.u, ArtinAllFields.Sheet.apply_u]; exact ArtinAllFields.Sheet.map_globalCharacterIdeal_le_iff.1 (σ.map_IU_last_eq_span_t H).le a ha.1
  have lead (m f) : σ.Γ.lead m (σ.Γ.u a ^ m * f) = σ.Γ.j f * (σ.Γ.j γ * σ.Γ.diamondElement₂ σ.Γ.a) ^ m := by
    rw [hγ, mul_pow, mul_assoc, σ.lead_eq H, map_mul, map_pow]; ring
  have law {c} (h : Mode Th n c) : (c : σ.Γ.C) ∣ σ.Γ.j γ * σ.Γ.diamondElement₂ σ.Γ.a - σ.Γ.diamondElement₂ a := by
    rw [← show σ.Γ.lead 1 (σ.Γ.u a) = σ.Γ.j γ * σ.Γ.diamondElement₂ σ.Γ.a by simpa using lead 1 1]
    obtain rfl | ⟨-, l⟩ := h
    exacts [σ.Γ.law_mod_p H.one (ih H σ) ha, by simp [l σ a ha]]
  rw [← residue_ne_zero_iff_isUnit, ← CollisionDescent.res_eq.2 (Ideal.mem_of_dvd _ (law (.inl rfl)) (CollisionDescent.p_max σ.Γ.sends)), residue_ne_zero_iff_isUnit] at br
  have nat (i) {X : Type} [CommRing X] [IsLocalRing X] {g : L.Z →+* X} {x} (e : L.y.map g = x) (on : Th.IsPointOfSheet x) : φ i S X x = g (φ i S _ L.y) :=
    e ▸ (ok i).map S le le_rfl L.y g ⟨L.sheet.on, rd.deep, rd.large, L.y.centre_map L.k ▸ L.atSeed.chain⟩ (e ▸ on)
  choose z hz using fun i => dv m (φ i S _ L.y) (by
    rw [← nat i L.gen_y σ.Γ.sheet.on, hγ, mul_pow, ((IsUnit.of_map σ.Γ.j γ (isUnit_of_mul_isUnit_left br)).pow m).mul_right_dvd]; exact ord i)
  have val (i) {X : Type} [CommRing X] [IsLocalRing X] {g : L.Z →+* X} {x} (e : L.y.map g = x) (on : Th.IsPointOfSheet x) :
      φ i S X x = x (S.u O _ a) ^ m * g (z i) := by rw [nat i e on, hz, map_mul, map_pow, ← e]; rfl
  refine ⟨fun i => L.toX (z i), fun i => val i L.toX_y on, fun {c G e r} mode sym => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, ∀ {R : Type} [CommRing R] {g : L.W →+* R} {f}, g.comp L.u = f →
      g w = (∑ i, f (Coef.ev σ.𝒜.P (G i)) * g (L.k (z i))) * (σ.𝒜.P.map f).lastTriple S a ^ m - p ^ e * f r := by
    refine ⟨(∑ i, L.u (Coef.ev σ.𝒜.P (G i)) * L.k (z i)) * (σ.𝒜.P.map L.u).lastTriple S a ^ m - p ^ e * L.u r, ?_⟩
    rintro R _ g _ rfl
    rw [← L.atSeed.map_triple rd]; simp
  have dC : (p ^ e * c : σ.Γ.C) ∣ L.toC w := by
    have v (i) : σ.val (φ i) = σ.Γ.u a ^ m * L.gen (z i) := val i L.gen_y σ.Γ.sheet.on
    simp only [Site.IsSym, Site.form, v, lead, ← L.toC_k, ← mul_assoc, ← Finset.sum_mul] at sym
    have := (br.pow m).dvd_mul_right.1 ((dvd_sub_left (dvd_mul_right _ _)).1 (dvd_of_mul_right_dvd sym))
    exact (sym.sub (mul_dvd_mul this ((law mode).trans (sub_dvd_pow_sub_pow _ _ m)))).trans (dvd_of_eq (by rw [hw L.toC_u, GenericLocalData.diamondElement₂, GenericLocalData.diamondElement₂]; ring))
  have dW : (p ^ e * c : L.W) ∣ w := by
    obtain rfl | ⟨rfl, -⟩ := mode
    · rw [← pow_succ] at dC ⊢; exact L.p_dvd.2 _ _ dC
    · simpa [map_eq_zero_iff _ L.injective] using dC
  simpa only [hw L.toR_u, L.toR_k, map_mul, map_pow, map_natCast] using map_dvd L.toR dW

variable (τ : Site Th n A T) (le : S ≤ T) {π : τ.𝒜.A →ₐ[O] σ.𝒜.A} (loc : IsLocalHom π.toRingHom) (eq : τ.𝒜.P.map π.toRingHom = σ.𝒜.P)
include le loc eq

theorem lower_at {x : Pt O (T.Tor (n + 2)) σ.Γ.X} (hx : OnChain Th x) (unr : T.Unr S x) (ex : ArtinAllFields.Sheet.LevelChange₄.dn S x = σ.Γ.x)
    {φ : ι → Fam F O n} {V} (lV : V ≤ T) (ok : ∀ i, Fam.Ok Th (φ i) V T) (ord : ∀ i, τ.Ord m (φ i)) :
    (∀ i, σ.t ^ m ∣ φ i T _ x) ∧ ∀ {c G e r}, Mode Th n c → τ.IsSym e c (τ.form m G φ) r →
      σ.IsSym e c (∑ i, σ.Γ.c (Coef.ev σ.𝒜.P (G i)) * σ.Γ.lead m (φ i T _ x)) (π r) := by
  have rd := σ.Γ.ready
  have on := CollisionDescent.on_local H.one hx.large hx.on σ.Γ.j
  have ch := (x.centre_map σ.Γ.j).symm ▸ hx.chain
  have s := Base.AtSeed.sends_up (f := σ.Γ.c) (by rw [ArtinAllFields.Sheet.LevelChange₄.dn_map, ex]; exact σ.Γ.atSeed) rd ⟨H.one, H.two, rd.large, hx.large, le⟩
    (ih H τ) hx.deep on ch (ArtinAllFields.Sheet.LevelChange₄.unr_map unr _) (InitialPoints₂.cmp_p σ.Γ.cmp).2
  have e' : τ.𝒜.P.map (σ.Γ.c.comp π.toRingHom) = σ.𝒜.P.map σ.Γ.c := eq ▸ rfl
  obtain ⟨a, l⟩ := LevelRefinement.lifts rd le hx.large.toFull σ.Γ.mem
  have br : (τ.𝒜.P.map (σ.Γ.c.comp π.toRingHom)).lastTriple T a = σ.Γ.diamondElement₂ σ.Γ.a := by
    rw [e', ← l.old]; exact Tm.lastTriple_level le hx.deep (σ.Γ.c.comp σ.𝒜.ι) l.new
  have u : x (T.u O _ a) = σ.t := by
    rw [Site.t, GenericLocalData.u, ArtinAllFields.Sheet.apply_u, ArtinAllFields.Sheet.apply_u, ← l.old, ← ex]
    exact congrArg (·.1 - 1) (LevelRaising₂.dl_eq_dl_dn_mapH unr l.new _)
  obtain ⟨f₀, v, h⟩ := spec H τ hx.on ⟨τ.𝒜.sends_comp hx.deep π loc eq (CollisionDescent.p_max s) (fun j => s.le (InitialPoints₂.t_mem _ j)) s.torus s.order,
    on.near.seed, ch, (congrArg (·.t (.last n)) e').trans σ.Γ.atSeed.cone, by have := σ.Γ.atSeed.spans; rwa [← eq] at this⟩ l.mem
    (by rw [br]; exact σ.Γ.isUnit) lV ok ord
  rw [u] at v
  refine ⟨fun i => ⟨_, v i⟩, fun mode sym => ?_⟩
  have := h mode sym
  rw [br] at this
  simp only [RingHom.comp_apply, ev_map τ.𝒜.P π.toRingHom, eq] at this
  simp only [v, σ.lead_eq H, ← mul_assoc, ← Finset.sum_mul]
  exact this

theorem lower_step (inf : S.InfOrder S T) {φ : ι → Fam F O n} (ok : ∀ i, Fam.Ok Th (φ i) S T) (ord : ∀ i, τ.Ord m (φ i)) :
    (∀ i, σ.Ord m (φ i)) ∧ ∀ {c G e r}, Mode Th n c → τ.IsSym e c (τ.form m G φ) r → σ.IsSym e c (σ.form m G φ) (π r) := by
  have W : LevelRaising₂.Two Th S T := ⟨H.one, H.two, σ.Γ.ready.large, τ.Γ.ready.large, le⟩
  obtain ⟨x, on, unr, ex, s⟩ := σ.Γ.exists_raise W (ih H τ) τ.Γ.ready.deep
    (fun i l lt w a b => BaseChange₃.general_spares W.uS σ.Γ.generic.1 (inf w a b) (BaseChange₃.ratios_mem_quots lt.ne)) π loc eq
  have hx : OnChain Th x := ⟨on, τ.Γ.ready.deep, W.hT, x.centre_map σ.Γ.j ▸ s.chain⟩
  have v (i) : φ i T _ x = σ.val (φ i) :=
    ((ok i).lower S T le_rfl le le_rfl x hx unr (show OnChain Th (ArtinAllFields.Sheet.LevelChange₄.dn S x) from ex ▸ σ.onChain H)).trans (congrArg _ ex)
  have := lower_at H σ τ le loc eq hx unr ex le ok ord
  simp only [v] at this
  exact this

end Tr
end ArtinAllFields.EisensteinLadder
