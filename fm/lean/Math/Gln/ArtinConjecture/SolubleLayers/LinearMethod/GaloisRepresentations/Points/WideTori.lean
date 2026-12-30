import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.IrreducibleDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.LocalInvariants
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.TameQuotients
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K} {θ : Sys D Λ} {x : 𝔸 D.B Λ S →+* R} {Q : ι → Marked p} {γ : D.GK} {b : Bool} {A k : Type} [CommRing A]
  [CA.IsCNL A] [Field k] [Algebra A k] [Algebra A R] {ρ : Det D.GK (ZMod p) Λ}

variable (Λ S) in
def thru (G : Set D.GK) : Ideal (𝔸 D.B Λ S) := .span ((fun g => (univ D.B Λ S g : 𝔸 D.B Λ S) - 1) '' G)

theorem AreTame.isPrime [IsDomain Λ] {g : ι → D.GK} (h : AreTame S fun i => (g i : 𝔾 p)) :
    (thru Λ S (.range g)).IsPrime ∧ (thru Λ S (.range g)).comap (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _) =
      Iwasawa.augIdeal Λ (.range fun i => toTorus D.K.toSubgroup S.S (g i)) := by
  obtain ⟨ε, h, -, e, k⟩ := WideToriPoints.exists_endo h
  rw [thru, ← k, ← Iwasawa.augIdeal_topologicalClosure (p := p), ← e, ← Iwasawa.ker_push (p := p)]
  refine ⟨RingHom.ker_isPrime _, Ideal.ext fun a => ?_⟩
  rw [Ideal.mem_comap, RingHom.mem_ker, ArtinSoluble.L.Edge.map_algebraMap, _root_.map_eq_zero_iff _ (ArtinSoluble.L.Edge.algebraMap_injective _)]
  simp

theorem exists_wide [IsDomain Λ] {S₀} (hS : D.IsGoodModulus S₀) (hc : D.CStable S₀) {w} (hw : w ∉ S₀) (hg : D.Good w)
    (hd : w.IsDeep D.K) (hγ : w.IsFrob D.K γ) (hℓ : D.B.ell γ = 0) :
    ∃ (S : Lev D.K) (k : Type) (_ : Field k) (x : 𝔸 D.B Λ S →+* k), S₀ ⊆ S.S ∧ D.CStable S.S ∧ IsWide x γ ∧
      chi x (D.cK γ) ≠ 1 :=
  let ⟨S, k, i, x, h⟩ := WideToriPoints.exists_wide (Λ := Λ) hS hc hw hg hd hγ hℓ; ⟨S, k, i, x, h.2⟩

theorem IsWide.at_ne_zero [IsDomain Λ] {x : 𝔸 D.B Λ S →+* k} (h : IsWide x γ) {g} (hg : chi x g ≠ 1) {P : Λ[X]} (hP : P ≠ 0) :
    x (at' D.B S g P) ≠ 0 :=
  WideToriPoints.aeval_ne_zero x _ (Set.forall_mem_image.2 fun g e => (Base.HasEll.ellOn_apply g).trans (h.ell g e)) (h.ker.trans (WideToriPoints.span_eq _))
    (g := toTorus _ _ g) (fun e => hg (Units.ext e)) hP

variable (S) in
def ramificationClassKer : Subgroup D.GK := (ramKer D.K D.pR).subgroupOf _ ⊓ (toCl D.K.toSubgroup S.S).toMonoidHom.ker

theorem Sound.adapted {x : 𝔸 D.B Λ S →+* k} {r l} (h : Sound x γ b A r l) (hγ : eps p γ = 1) {v} (hv : v ∈ S.S \ D.pR)
    {τ : D.GK} (hτ : ↑τ ∈ v.I) (ho : ¬ IsOfFinOrder (chi x τ)) :
    Adapted (K := D.K) A (tw x b r) S.S (ramificationClassKer S) γ τ l ∧ tw x b r τ = (chi x τ : k) • 1 := by
  obtain ⟨j, _, hj⟩ := h.base
  have m : τ.1 ∈ ramKer D.K D.pR := I_le_ramKer _ hv.2 ⟨hτ, τ.2⟩
  have sc {g : D.GK} (m : g.1 ∈ ramKer D.K D.pR) : tw x b r g = (chi x g : k) • 1 := by
    rw [WideToriPoints.tw_apply, WideToriPoints.branch_ramKer b m, h.rep.ramKer D.isGoodModulus_basePlaces.stable m, Units.val_one, map_one, map_one, one_mul]
  refine ⟨⟨WideToriPoints.regular_of_base h.regular (WideToriPoints.isRep_tw j hj h.good h.rep b),
    ⟨fun y a g => ⟨conj_mem_ramKer g.2 a.1, (MonoidHom.normal_ker _).1 y a.2 g⟩⟩,
    ((isClosed_ramKer _ _).preimage continuous_subtype_val).inter (isClosed_singleton.preimage (toCl _ S.S).continuous),
    fun g ⟨w, n, i⟩ => ⟨I_le_ramKer _ (n <| Set.union_subset h.good.pPlaces_subset h.good.R_subset ·) ⟨i, g.2⟩, toCl_inertia n i⟩,
    fun g a => ⟨?_, WideToriPoints.eps_ramKer a.1⟩, fun g => ⟨?_, by simp⟩, ⟨WideToriPoints.eps_ramKer m, _, sc m, mt Units.isOfFinOrder_val.1 ho⟩, hγ, ?_⟩, sc m⟩
  · obtain ⟨χ, hχ⟩ := WideToriPoints.exists_cl x
    rw [sc a.1, ← hχ, show toCl _ S.S g = 1 from a.2, map_one, Units.val_one, one_smul]
  · have := mul_mem m (conj_mem_ramKer g.2 (inv_mem m))
    refine Subgroup.mem_subgroupOf.2 ?_
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using this
  · simpa only [WideToriPoints.tw_apply, h.branch, h.through, Units.val_one, map_one, one_mul, one_smul] using h.line

theorem WideToriPoints.toCl_eq (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (i) : toCl _ S.S (inK D.K.toSubgroup (Q i).φ) = toCl _ S.S γ :=
  (MonoidHom.eq_iff _).2 (h.frob i).2

theorem WideToriPoints.ell_eq (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (i) : D.B.ell (inK D.K.toSubgroup (Q i).φ).1 = D.B.ell γ := by
  have := congrArg (D.B.ellOn (toCl D.K.toSubgroup S.S)) (toCl_eq h i)
  rwa [Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply] at this

theorem WideToriPoints.good (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (hg : D.IsNontrivialInGamma γ) (i) : D.Good (Q i).w := by
  have := congrArg (D.clToΓ S.level.pPlaces_subset) (toCl_eq h i)
  rw [D.clToΓ_toCl, D.clToΓ_toCl, inK_of_mem (h.deep i).isFrob.1] at this
  exact ⟨fun m => h.not_mem i (S.level.pPlaces_subset m), _, (h.deep i).isFrob.mem_D, _, this.trans_ne hg.2⟩

theorem InCoset.areLines (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (hS : D.IsGoodModulus S.S) (hx : chi x γ = 1)
    (hb : D.branch Λ θ.b γ = 1) (hg : D.IsNontrivialInGamma γ) (hℓ : D.B.ell γ = 0) (root : ∀ i, (θ.H (Q i).w).eval 1 = 0)
    {r : MatRep D.GK (ZMod p) R} (hr : r.IsRep A D.pR) {l} (hl : IsLineMat 1 (r γ) l 0 0) : θ.AreLines x Q r fun _ => l where
  toIsNew := h.toIsNew
  unr i := (Place.I_le_D _).trans (h.le i)
  good := WideToriPoints.good h hg
  ell i := by rw [← hℓ, ← WideToriPoints.ell_eq h i, inK_of_mem (h.deep i).isFrob.1]
  root := root
  branch i := ((MonoidHom.eq_iff _).2 (WideToriPoints.branch_ramKer _ (h.frob i).1)).trans hb
  through i := by obtain ⟨χ, hχ⟩ := WideToriPoints.exists_cl x; rwa [← hχ, WideToriPoints.toCl_eq h, hχ]
  line i := by rwa [(MonoidHom.eq_iff r).2 (hr.ramKer D.isGoodModulus_basePlaces.stable (h.frob i).1)]

theorem InCoset.H_eq (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (hS : D.IsGoodModulus S.S) {H} (hρ : IsDet ρ H)
    (hγ : Fix.IsPivot D.B D.toR ρ γ) (i) : H (Q i).w = ρ.poly γ := by
  rw [← WideToriPoints.poly_ramKer hρ γ (Subgroup.mem_subgroupOf.1 (h.frob i).1), mul_inv_cancel_left, hρ.frob _ (h.not_mem i <| hS.R_subset ·) (WideToriPoints.good h hγ.good i) (h.deep i).deep _
    ((coe_φ (h.deep i)).symm ▸ (h.deep i).isFrob) ((WideToriPoints.ell_eq h i).trans hγ.ell)]

theorem InCoset.clear (h : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (hc : D.CStable S.S) (hx : chi x (D.cK γ) ≠ 1) :
    Clear x (S.S ∪ primes D.K Q) := fun w n m => by
  obtain ⟨i, g, hg, e⟩ := Set.mem_iUnion.1 (m.resolve_left fun m => n (.inl (hc.mem_of_c_smul S.level.stable w m)))
  obtain ⟨y, rfl⟩ : ∃ y : D.GK, w = y.1 • D.c • (Q i).w :=
    ⟨⟨_, (D.mem_Kc.1 (inv_mem D.conjugation_mem_conjugationFixedField)).resolve_left fun m => D.c_notMem_K (inv_mem_iff.1 m)⟩ * D.cK ⟨g, hg⟩, by simp [mul_smul, e]⟩
  refine ⟨y * D.cK (inK _ (Q i).φ) * y⁻¹, Place.conj_mem_D_smul.2 (Place.conj_mem_D_smul.2 ((coe_φ (h.deep i)).symm ▸ (h.deep i).isFrob.mem_D)), ?_⟩
  obtain ⟨χ, hχ⟩ := WideToriPoints.exists_cl x
  rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← hχ, show toCl _ S.S (D.cK (inK _ (Q i).φ)) = toCl _ S.S (D.cK γ) from
    inv_injective (congrArg (D.clFlip S.level.stable hc) (WideToriPoints.toCl_eq h i)), hχ]

theorem Sys.AreLines.toThrough {r ℓ} (h : θ.AreLines x Q r ℓ) (hS : D.IsGoodModulus S.S) : θ.Through x Q :=
  ⟨h.toIsNew, hS, h.good, h.root, h.branch, h.through⟩

theorem IsDet.exists_rep [IsLocalRing R] {H} (hρ : IsDet ρ H) (hS : D.IsGoodModulus S.S)
    (j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A) [IsLocalHom j] (hj : ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a))
    (irr : ρ.IrreducibleAt ⊤ ((maximalIdeal R).comap (x.comp (algebraMap Λ _)))) (root : (ρ.poly γ).eval 1 = 0)
    (simple : IsUnit (x (algebraMap Λ _ ((ρ.poly γ).derivative.eval 1)))) :
    ∃ (r : MatRep D.GK (ZMod p) R) (l : _), ρ.map (x.comp (algebraMap Λ _)) = .of r ∧ r.IsRep A D.pR ∧ IsLineMat 1 (r γ) l 0 0 ∧
      ∀ b, (tw x b r).IsRep A S.S ∧ HasNoResidualInvariantsAboveP (K := D.K) A (tw x b r) := by
  have irr := Det.irreducible_iff.2 (Det.irreducibleAt_map.2 irr)
  have h0 : ((ρ.map (x.comp (algebraMap Λ _))).poly γ).eval 1 = 0 := by rw [Det.map_poly, eval_one_map, root, map_zero]
  have h1 : IsUnit (((ρ.map (x.comp (algebraMap Λ _))).poly γ).derivative.eval 1) := by rwa [Det.map_poly, derivative_map, eval_one_map]
  obtain ⟨r, hr⟩ := WideToriPoints.exists_of irr h0 h1
  rw [hr] at irr h0 h1
  obtain ⟨l, hl⟩ := WideToriPoints.exists_line h0 h1
  have rep := WideToriPoints.isRep_of j hj hr hρ irr
  exact ⟨r, l, hr, rep, hl, fun b => ⟨WideToriPoints.isRep_tw j hj hS rep b, WideToriPoints.localInv_twist_eq_bot j hj hr b⟩⟩

theorem IsWide.exists_sound [IsDomain Λ] {x : 𝔸 D.B Λ S →+* k} (h : IsWide x γ) {H} (hρ : IsDet ρ H)
    (j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A) [IsLocalHom j] (hj : ∀ a, x (algebraMap _ _ a) = algebraMap A k (j a))
    (irr : ρ.IrreducibleAt ⊤ ⊥) (root : (ρ.poly γ).eval 1 = 0) (simple : (ρ.poly γ).derivative.eval 1 ≠ 0)
    (hb : D.branch Λ b γ = 1) : ∃ r l, ρ.map (x.comp (algebraMap Λ _)) = .of r ∧ Sound x γ b A r l := by
  obtain ⟨v, hv, g, gI, ne⟩ := h.ram
  have inj {a : Λ} (n : a ≠ 0) : IsUnit (x (algebraMap Λ _ a)) := by
    have := (h.at_ne_zero ne (C_ne_zero.2 n)).isUnit
    rwa [WideToriPoints.x_at, eval₂_C] at this
  have irr := irr.mono (𝔮 := (maximalIdeal k).comap (x.comp (algebraMap Λ _))) le_rfl fun a m => by_contra fun n => m (inj n)
  obtain ⟨r, l, hr, rep, hl, W⟩ := hρ.exists_rep h.good j hj irr root (inj simple)
  refine ⟨r, l, hr, h.good, ⟨j, ‹_›, hj⟩, rep, ⟨D.p_ne_two, D.K_complex, S.level, ⟨v, hv.1, fun m => hv.2 (.inl m)⟩, (W b).1.base _,
    WideToriPoints.spans_tw (hr ▸ Det.irreducible_iff.2 (Det.irreducibleAt_map.2 irr)) b, fun w m => ?_⟩, ⟨v, hv, g, gI, fun n hn => ?_⟩, h.through, hb, hl⟩
  · obtain ⟨g, gD, ne⟩ := h.dec w m
    exact WideToriPoints.no_inv j hj hr b gD fun P e => (h.at_ne_zero ne fun z => by simp [z] at e).isUnit
  · have := (h.at_ne_zero ne (X_pow_sub_C_ne_zero hn 1)).isUnit
    rwa [WideToriPoints.x_at, eval₂_sub, eval₂_X_pow, eval₂_C, map_one] at this

end ArtinSoluble.L.Rep
