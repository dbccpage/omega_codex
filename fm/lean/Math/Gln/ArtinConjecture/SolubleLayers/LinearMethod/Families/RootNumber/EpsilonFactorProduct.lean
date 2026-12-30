import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.TameGaussSums
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.DualForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.Complex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.AvatarAboveP

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {K : IntermediateField ℚ Qb} [NumberField K] {c j : GQ} {q : QPlace} {M : ℕ}
open C.Zeta.FunctionalEquation₂ (lo)
open Z (primeOf)

variable (B c j q χ) in
structure Central (G : Subgroup GQ) : Prop where
  notMem : c ∉ B.E
  invol : Invol G j
  comm : c * j * c⁻¹ * j⁻¹ ∈ G
  mu : ∀ g ∈ G, C.cyc p g ∈ U p
  dual : ∀ g ∈ G, χ (c * g * c⁻¹) = C.cyc p g / χ g
  inertia : ∀ v : QPlace, ∀ g ∈ G, g ∈ v.I → χ g ∈ U p
  inert : ∀ v, c • v ∈ primeOf G v → j • v ∉ primeOf G v ∧ (∀ g ∈ G, g ∈ v.D → χ g ∈ U p) ∧ (v ∉ primeOf G q → ∀ g ∈ G, g ∈ v.I → χ g = 1)
  fix : c • q ∈ primeOf G q
  unram : ∀ v : QPlace, ∀ i ∈ v.I, c⁻¹ * i ∉ G

theorem same_side (le : grp K ≤ B.E) {g h a : GQ} (e : pl K (B.inducedPlace g) = pl K v) (f : pl K (B.inducedPlace h) = pl K (a • v)) :
    (h ∈ B.E ↔ a ∈ B.E) ↔ g ∈ B.E := by
  obtain ⟨x, hx, rfl⟩ := (C.Zeta.place_eq_iff_exists_smul K).1 e
  obtain ⟨y, hy, f⟩ := (C.Zeta.place_eq_iff_exists_smul K).1 f
  obtain ⟨s, e⟩ := (B.inducedPlace_eq_iff g (h * y⁻¹ * a * x)).1 (by simp [B.inducedPlace_mul, f])
  have m : toAbsoluteGalois p (B.dec (ofAbsGaloisRat p g) s) ∈ B.E.toSubgroup := B.auxElement_mem_limitFieldOfE
  rw [Hecke.toAbsoluteGalois_dec, toAbsGaloisRat_ofAbsGaloisRat] at m
  have := congrArg (· ∈ B.E.toSubgroup) e
  simp only [Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff, le hx, le hy, m, iff_true] at this
  exact this.to_iff

theorem inert_ne (le : grp K ≤ B.E) (n : c ∉ B.E) (e : pl K (c • v) = pl K v) : v.char ≠ p := fun h => by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace h
  simpa [n] using same_side le rfl e.symm

open C.Zeta.TateFactors in
theorem exists_signs (le : grp K ≤ B.E) (le₀ : grp K ≤ grp B.F₀) (n : c ∉ B.E) (hc : Invol (grp K) c) (h : HasWt B (grp K) χ k) {η : AutomorphicRepresentationsGL.Hecke K}
    (av : IsPadicAvatar₂ B.ι η χ) (hk : ∀ g, ∀ a ∈ grp B.F₀, k (g * a) = k g) (two : 2 ∣ (grp K).relIndex (B.E ⊓ grp B.F₀))
    (un : ∀ v : QPlace, ∀ g ∈ grp K, g ∈ v.I → χ g ∈ U p) : ∃ e : C.Zeta.Pl K → ℂ, (mulSupport e).Finite ∧ ∏ᶠ w, e w = 1 ∧
    (∀ v : QPlace, v.char ≠ p → e (pl K v) = 1) ∧ ∀ v, ∃ u, (u = v ∨ u = c • v) ∧ B.ι (lo η (pl K u) (-1) * (e (pl K v) * e (pl K (c • v)))) ∈ U p := by
  classical
  obtain ⟨_, κ, av', al, hκ⟩ := C.Zeta.TateFactors.exists_hecke (B := B.toZ) h
  obtain rfl := av.unique av'
  obtain ⟨g, hg, eg⟩ : ∃ g : (K →+* ℂ) → GQ, (∀ τ, C.Zeta.emb K (g τ) = τ) ∧ ∀ τ, placeOfEmbedding₃ B.toZ τ = pl K (B.inducedPlace (g τ)) :=
    ⟨_, fun τ => Exists.choose_spec (p := (C.Zeta.emb K · = τ)) (C.Zeta.emb_onto K τ), fun _ => rfl⟩
  let s (g : GQ) : ℂ := if g ∈ B.E then (-1) ^ k g else 1
  let e (w) := ∏ τ with pl K (B.inducedPlace (g τ)) = w, s (g τ)
  have one {w} (h : ∀ g, pl K (B.inducedPlace g) = w → g ∉ B.E) : e w = 1 := Finset.prod_eq_one fun τ m => if_neg (h _ (Finset.mem_filter.1 m).2)
  have all {v} (h : ∀ g, pl K (B.inducedPlace g) = pl K v → g ∈ B.E) : B.ι (lo η (pl K v) (-1) * e (pl K v)) ∈ U p := by
    have A := C.Zeta.isArt K
    have := un v _ (A.mem v (-1)).2 (A.inertia _ _ (by simp [C.Zeta.ord]))
    have r (x θ) : res x θ (-1) = θ (-1) := by simp [res, up]
    rwa [avatar_art_eq_rs_mul_algAt av al, show rs η (pl K v) (-1) = lo η (pl K v) (-1) from r _ _, show algAt B.toZ κ (pl K v) (-1 : Kˣ) = e (pl K v) from
      Finset.prod_congr (by simp [eg]) fun τ m => by simp [s, h _ (Finset.mem_filter.1 m).2, ← hκ, hg]] at this
  have sub : mulSupport e ⊆ Finset.univ.image fun τ => pl K (B.inducedPlace (g τ)) := fun w h =>
    Finset.mem_image.2 (Finset.filter_nonempty_iff.1 (Finset.nonempty_of_prod_ne_one h))
  refine ⟨e, .subset (Finset.finite_toSet _) sub, ?_, fun v h => one fun g e => (h ?_).elim, fun v => ?_⟩
  · have : Finite (GQ ⧸ grp K) := Subgroup.quotient_finite_of_isOpen _ K.fixingSubgroup_isOpen
    have := (grp K).finiteIndex_of_finite_quotient
    have hs (g) (a) (m : a ∈ B.E.toSubgroup ⊓ grp B.F₀) : s (g * a) = s g := by simp only [s, hk g a m.2, mul_mem_cancel_right (show a ∈ B.E from m.1)]
    rw [finprod_eq_prod_of_mulSupport_subset _ sub, Finset.prod_image' (fun τ => s (g τ)) fun _ _ => by rfl, ← finprod_eq_prod_of_fintype,
      ← prod_cosets (le_inf le le₀) hs (fun g => by simp +contextual [s, sq, ← mul_zpow]) two]
    refine finprod_eq_of_bijective (fun τ => (g τ : GQ ⧸ grp K)) ⟨fun a b e => ?_, QuotientGroup.mk_surjective.forall.2 fun a => ?_⟩ fun τ => ?_
    · rwa [QuotientGroup.eq, ← C.Zeta.emb_eq_iff K, hg, hg] at e
    · exact ⟨_, QuotientGroup.eq.2 ((C.Zeta.emb_eq_iff K).1 (hg _))⟩
    · obtain ⟨a, x⟩ := QuotientGroup.mk_out_eq_mul (grp K) (g τ)
      rw [x, hs _ _ (le_inf le le₀ a.2)]
  · obtain ⟨x, -, rfl⟩ := (C.Zeta.place_eq_iff_exists_smul K).1 e; simp
  by_cases! h : ∀ g, pl K (B.inducedPlace g) = pl K v → g ∉ B.E
  · obtain ⟨i, ii, hi⟩ := hc.act
    rw [one h, one_mul]
    refine ⟨_, .inr rfl, all fun g m => ?_⟩
    have : pl K (B.inducedPlace (g * c⁻¹)) = pl K v := by rw [B.inducedPlace_mul, inv_inv, hi, m, hi, ii]
    simpa [n, h _ this] using same_side le this m
  · obtain ⟨a, x, y⟩ := h
    rw [one (w := pl K (c • v)) fun g m => by simpa [n, y] using same_side le x m, mul_one]
    exact ⟨_, .inl rfl, all fun g m => by simpa [y] using same_side (a := 1) le x (by rwa [one_smul])⟩

theorem conj_dual (pol : π.Polarised c) (d : ArtinGalois.Z.IsDual π π₁) : π₁.IsConj c π :=
  ⟨d.1 ▸ pol.field, (pol.dual.and d.2).mono fun _ ⟨⟨_, a, b⟩, _, x, y⟩ => by rw [b, y, ofRoots_inv (a.symm.trans x)]⟩

section
variable {x : WeilDeligneTheory.Pt} {θ μ : x.Kˣ →* ℂˣ}

theorem epsilon_mul_epsilon_dual (a : Continuous θ) (b : Continuous μ) (o : Odd M) (e : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits x.v, μ u ^ M = 1) :
    ep (θ * μ) * ep (θ⁻¹ * WeilDeligneTheory.E.om x 1 * μ⁻¹) = θ (-1) := by
  have := C.Zeta.FunctionalEquation₂.epsilonFactor_mul_dual (χ := θ * μ) (a.mul b)
  have e := e (-1) (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (by simp))
  rw [← μ.map_pow, o.neg_one_pow] at e
  rwa [C.Zeta.FunctionalEquation₂.epsilonFactor_zero, C.Zeta.FunctionalEquation₂.epsilonFactor_zero, MonoidHom.mul_apply, e, mul_one, mul_inv, mul_right_comm] at this

theorem prod_ep_mul_eq_pow {n} {μ : Fin n → x.Kˣ →* ℂˣ} (un : ∀ i, ∀ u ∈ WeilDeligneTheory.F.CompletionUnits x.v, μ i u = 1) {a} (z : 0 ∉ a) (o : a.prod = 1)
    (e : ofRoots a = ofRoots (Finset.univ.val.map fun i => (μ i (SymplecticTransfer.unif x.v) : ℂ))) : ∏ i, ep (θ * μ i) = ep θ ^ n := by
  obtain rfl := Multiset.map_injective inv_injective (((roots_ofRoots a).2.2 z).symm.trans ((congrArg _ e).trans ((roots_ofRoots _).2.2 (by simp))))
  simp only [mul_comm θ, ep_mul_of_unramified (θ := θ) (un _) (γ := SymplecticTransfer.unif x.v ^ (WeilDeligneTheory.cond x θ + C.Zeta.TateFactors.dif x)) (by rw [WeilDeligneTheory.F.completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, mul_one]),
    MonoidHom.map_zpow, Units.val_zpow_eq_zpow_val]
  rw [Finset.prod_map_val] at o
  rw [Finset.prod_mul_distrib, Finset.prod_zpow, o]; simp
end

section
variable {η : AutomorphicRepresentationsGL.Hecke K} (eG : π.G = grp K) (le : π.G ≤ B.E) (pol : π.Polarised c) (tor : ∀ v, ToralAt π v M) (hχ : HasWt B (grp K) χ k) (av : IsPadicAvatar₂ B.ι η χ)
include eG le pol tor hχ av

omit eG le pol tor av in
theorem wt_dual (le : grp K ≤ B.E) : HasWt B (grp K) (C.cyc p / χ) (1 - k) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using (hasWt_cyc K.fixingSubgroup_isOpen).mul le (hχ.zpow le (-1))

end

theorem Central.prod_mem (h : Central B χ c j q (grp K)) (le : grp K ≤ B.E) (le₀ : grp K ≤ grp B.F₀) (hc : Invol (grp K) c) (hχ : HasWt B (grp K) χ k)
    {η : AutomorphicRepresentationsGL.Hecke K} (av : IsPadicAvatar₂ B.ι η χ) (hk : ∀ g, ∀ a ∈ grp B.F₀, k (g * a) = k g) (two : 2 ∣ (grp K).relIndex (B.E ⊓ grp B.F₀))
    (ram : ¬ ∀ g ∈ grp K, g ∈ q.I → χ g = 1) {f : C.Zeta.Pl K → ℂ} (fin : (mulSupport f).Finite) {N : ℕ} (odd : Odd N)
    (pair : ∀ v, f (pl K v) * f (pl K (c • v)) = lo η (pl K v) (-1) ^ N) (inert : ∀ v, pl K (c • v) = pl K v → f (pl K v) = ep (lo η (pl K v)) ^ N) :
    B.ι (-∏ᶠ w, f w) ∈ U p := by
  classical
  obtain ⟨e, fe, e1, off, sg⟩ := exists_signs le le₀ h.notMem hc hχ av hk two h.inertia
  obtain ⟨a, aa, ha⟩ := hc.act
  obtain ⟨b, bb, hb⟩ := h.invol.act
  have ab : ∀ w, a (b w) = b (a w) := (C.Zeta.place_surjective_of_field K).forall.2 fun v => by simpa [← ha, ← hb, mul_smul] using place_smul_of_mem h.comm (j • c • v)
  have ine {v} : a (pl K v) = pl K v ↔ c • v ∈ primeOf (grp K) v := by rw [← ha, eq_comm]; exact C.Zeta.place_eq_iff_exists_smul K
  let s (w) : ℂ := if pl K q ≠ w then 1 else -1
  have fs : (mulSupport s).Finite := (Set.finite_singleton (pl K q)).subset (mulSupport_subset_iff'.2 fun w h => if_pos (Ne.symm h))
  have f1 := (fe.union fs).subset (mulSupport_mul e s)
  have f2 := f1.subset (mulSupport_pow _ N)
  have one {v} (i : a (pl K v) = pl K v) : ((pl K v).asIdeal.absNorm : ℂ_[p]) ∈ U p ∧ ∃ z : ℂ, f (pl K v) * (e (pl K v) * s (pl K v)) ^ N = z ^ N ∧
      B.ι ((C.Zeta.TateFactors.dx (WeilDeligneTheory.ptV K (pl K v))).real (WeilDeligneTheory.Pt.O _) * z) ∈ U p := by
    have ne := inert_ne le h.notMem ((ha v).trans i)
    obtain ⟨-, m, un⟩ := h.inert v (ine.1 i)
    have nm : ((pl K v).asIdeal.absNorm : ℂ_[p]) ∈ U p := by
      obtain ⟨o, e, -⟩ := hχ
      obtain ⟨φ, f⟩ := e ▸ Z.PartialLFunctionIdentity.exists_frob o v
      simpa only [cyc_frob ne f, inv_inv, C.Zeta.FunctionalEquation₂.absNorm_eq] using U.inv (h.mu φ f.1)
    have : WeilDeligneTheory.cond _ (lo η (pl K v)) = 0 ↔ pl K q ≠ pl K v := (ClassFieldsTheory.H.cond_zero (C.Zeta.FunctionalEquation₂.lo_cont η _)).trans <| (C.Zeta.TateFactors.unr_iff η _).symm.trans
      ⟨fun u e => ram ((av.unr_iff (inert_ne le h.notMem ((ha q).trans (ine.2 h.fix)))).1 (e ▸ u)), fun n => (av.unr_iff ne).2 (un (mt (C.Zeta.place_eq_iff_exists_smul K).2 n))⟩
    refine ⟨nm, _, ?_, epsilon_mul_sign_mem_principalUnits B.ι (C.Zeta.FunctionalEquation₂.lo_cont η _) (C.Zeta.FunctionalEquation₂.not_dvd K ne) nm (Z.PadicHeckeCharacter.recip_surj.forall.2 fun w =>
      (av.loc v ne w).subst (motive := (· ∈ U p)) (m _ (Z.PadicHeckeCharacter.mem_grp w) (C.Zeta.FunctionalEquation₂.mem_D w).1))⟩
    rw [inert v ((ha v).trans i), off v ne, one_mul, mul_pow, if_congr this rfl rfl]
  rw [show -∏ᶠ w, f w = ∏ᶠ w, f w * (e w * s w) ^ N by
    rw [finprod_mul_distrib fin f2, ← finprod_pow f1, finprod_mul_distrib fe fs, e1, finprod_eq_single s (pl K q) fun w h => if_pos h.symm]
    simp [s, odd.neg_one_pow]]
  refine prod_pairs (N := (U p).comap B.ι) ((fin.union f2).subset (mulSupport_mul _ _)) (i := fun w => if a w = w then b w else a w)
    (fun w => ?_) ((C.Zeta.place_surjective_of_field K).forall.2 fun v => ?_) ((C.Zeta.place_surjective_of_field K).forall.2 fun v => ?_)
  · obtain i | i := eq_or_ne (a w) w
    · simp [i, ab, bb w]
    · simp [i, aa w, i.symm]
  · split_ifs with i
    exacts [fun e => (h.inert v (ine.1 i)).1 ((C.Zeta.place_eq_iff_exists_smul K).1 ((hb v).trans e).symm), i]
  split_ifs with i
  · obtain ⟨nm, x, ex, hx⟩ := one i
    obtain ⟨-, y, ey, hy⟩ := @one (j • v) (by rw [hb, ab, i])
    have sq := C.Zeta.TateFactors.vol_sq (WeilDeligneTheory.ptV K (pl K v))
    rw [C.Zeta.TateFactors.dif_eq, zpow_natCast, show (WeilDeligneTheory.ptV K (pl K v)).q = (pl K v).asIdeal.absNorm from ClassFieldsTheory.H.q_eq _] at sq
    rw [h.invol.vol] at hy
    rw [← hb, ex, ey, ← mul_pow]
    refine pow_mem ?_ _
    rw [← one_mul (x * y), ← sq, mul_assoc, _root_.sq, mul_mul_mul_comm, Submonoid.mem_comap, B.ι.map_mul, B.ι.map_mul, B.ι.map_pow, map_natCast]
    exact mul_mem (pow_mem nm _) (mul_mem hx hy)
  have s1 {w} (i : a w ≠ w) : s w = 1 := if_pos fun e : pl K q = w => i (e ▸ ine.2 h.fix)
  obtain ⟨u, hu, m⟩ := sg v
  have m := pow_mem m N
  rw [← B.ι.map_pow, mul_pow, ← pair] at m
  rw [s1 i, s1 (aa.injective.ne i), mul_one, mul_one, mul_mul_mul_comm, ← mul_pow, ← ha]
  obtain rfl | rfl := hu
  · exact m
  · rwa [smul_smul, place_smul_of_mem hc.sq, mul_comm (f _)] at m

end ArtinSoluble.L.Fam.RootNumber₂
