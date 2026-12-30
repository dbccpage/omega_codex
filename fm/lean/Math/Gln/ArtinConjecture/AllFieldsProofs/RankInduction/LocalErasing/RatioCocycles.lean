import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.GeneratorValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalErasingSmoothness
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem mem_dec {v : F.Prime} {x : F.G} : x ∈ Dec v ↔ (x : 𝔾 p) ∈ v.place.D := Subgroup.mem_subgroupOf

def decEquiv (v : F.Prime) : Dec v ≃* Tate.Loc (F.K : Subgroup (𝔾 p)) v.place where
  toFun x := ⟨x.1.1, mem_dec.1 x.2, x.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, mem_dec.2 y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_decEquiv (v : F.Prime) : Continuous (decEquiv v) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

theorem continuous_decEquiv_symm (v : F.Prime) : Continuous (decEquiv v).symm := by
  apply Continuous.subtype_mk
  exact Continuous.subtype_mk continuous_subtype_val _

variable {v : F.Prime} (A κ : Type) [CommRing A] [Field κ] [Algebra A κ]

def Z1 (χ : Dec v →* A) : Submodule κ (Dec v → κ) where
  carrier := {h | (∀ g g', h (g * g') = h g + algebraMap A κ (χ g) * h g') ∧ IsCont A h}
  add_mem' {a b} ha hb := ⟨fun g g' => by simp only [Pi.add_apply, ha.1, hb.1]; ring, ha.2.add hb.2⟩
  zero_mem' := ⟨fun _ _ => by simp, IsCont.const 0⟩
  smul_mem' c h hh := ⟨fun g g' => by simp only [Pi.smul_apply, smul_eq_mul, hh.1]; ring, hh.2.const_smul c⟩

variable {A κ}

theorem mem_oneCocycles_iff {χ : Dec v →* A} {h : Dec v → κ} :
    h ∈ Z1 A κ χ ↔ (∀ g g', h (g * g') = h g + algebraMap A κ (χ g) * h g') ∧ IsCont A h := Iff.rfl

def rep (χ : Dec v →* A) : MatRep (Tate.Loc (F.K : Subgroup (𝔾 p)) v.place) Unit κ where
  toFun y := Matrix.of fun _ _ => algebraMap A κ (χ ((decEquiv v).symm y))
  map_one' := by ext; simp
  map_mul' a b := by ext i j; simp [Matrix.mul_apply]

theorem rep_lin (χ : Dec v →* A) (y) (x : Unit → κ) (u : Unit) :
    (rep (κ := κ) χ).lin y x u = algebraMap A κ (χ ((decEquiv v).symm y)) * x u := by
  simp [MatRep.lin, MatRep.tensor, rep, Matrix.mulVec, dotProduct]


def toLoc : (Dec v → κ) ≃ₗ[κ] (Tate.Loc (F.K : Subgroup (𝔾 p)) v.place → Unit → κ) where
  toFun h y _ := h ((decEquiv v).symm y)
  invFun H g := H (decEquiv v g) ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv h := funext fun g => by simp
  right_inv H := funext fun y => funext fun u => by simp

theorem mem_oneCocycles_iff_toLoc_mem (χ : Dec v →* A) (h : Dec v → κ) :
    h ∈ Z1 A κ χ ↔ toLoc h ∈ contCocycles A (rep (κ := κ) χ).lin ∅ := by
  rw [mem_oneCocycles_iff, mem_contCocycles]
  constructor
  · rintro ⟨m, c⟩
    refine ⟨fun y y' => funext fun u => ?_, ?_, fun _ k => k.elim⟩
    · simp only [toLoc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Pi.add_apply, rep_lin]
      exact m _ _
    · exact (c.comp (continuous_decEquiv_symm v)).map (LinearEquiv.funUnique Unit A κ).symm.toLinearMap
  · rintro ⟨m, c, -⟩
    refine ⟨fun g g' => ?_, ?_⟩
    · have := congrFun (m (decEquiv v g) (decEquiv v g')) ()
      rw [Pi.add_apply, rep_lin] at this
      simpa [toLoc] using this
    · have := (c.comp (continuous_decEquiv v)).map (LinearEquiv.funUnique Unit A κ).toLinearMap
      simpa [toLoc] using this


theorem tate_lin [IsCNL A] (hp : (p : A) ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) (χ : Dec v →* A) (y) (x : Unit → κ) (u : Unit) :
    ((rep (κ := κ) χ).tate A).lin y x u =
      algebraMap A κ (ψ (F.ε ((decEquiv v).symm y).1)) * algebraMap A κ (χ ((decEquiv v).symm y)⁻¹) * x u := by
  have := epsChar_eq (K := v.place.D ⊓ (F.K : Subgroup (𝔾 p))) (R := κ) hp ψ y
  simp [MatRep.lin, MatRep.tensor, MatRep.tate, MatRep.twist, MatRep.dual, rep, Matrix.mulVec, dotProduct]
  exact .inl (.inl (this.trans rfl))


def IsEps (ψ : ℤ_[p] →+* A) (χ : Dec v →* A) (κ : Type) [Field κ] [Algebra A κ] : Prop :=
  ∀ g : Dec v, algebraMap A κ (χ g) = algebraMap A κ (ψ (F.ε g.1))

theorem finrank_invariants [IsCNL A] (hp : (p : A) ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) (χ : Dec v →* A) :
    finrank κ ((rep (κ := κ) χ).tate A).lin.invariants = if IsEps ψ χ κ then 1 else 0 := by
  have ci (g : Dec v) : algebraMap A κ (χ g⁻¹) * algebraMap A κ (χ g) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  split_ifs with h
  · have : ((rep (κ := κ) χ).tate A).lin.invariants = ⊤ := by
      refine eq_top_iff.2 fun x _ => (Representation.mem_invariants _ _).2 fun y => funext fun u => ?_
      rw [tate_lin hp ψ, ← h]
      linear_combination x u * ci _
    rw [this, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
  · have : ((rep (κ := κ) χ).tate A).lin.invariants = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨g, hg⟩ := not_forall.1 h
      have key := congrFun ((Representation.mem_invariants _ _).1 hx (decEquiv v g)) ()
      rw [tate_lin hp ψ, MulEquiv.symm_apply_apply] at key
      have : (algebraMap A κ (χ g) - algebraMap A κ (ψ (F.ε g.1))) * x () = 0 := by
        linear_combination (-(algebraMap A κ (χ g))) * key + (algebraMap A κ (ψ (F.ε g.1))) * x () * ci g
      refine (Submodule.mem_bot κ).2 (funext fun u => ?_)
      cases u
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hg)
    rw [this, finrank_bot]

theorem finrank_oneCocycles (hv : Wild v) [IsCNL A] (hp : (p : A) ∈ maximalIdeal A) (χ : Dec v →* A) (hχ : IsCont A χ)
    (ψ : ℤ_[p] →+* A) : FiniteDimensional κ (Z1 A κ χ) ∧
      finrank κ (Z1 A κ χ) = v.place.locDeg F.G + 1 + if IsEps ψ χ κ then 1 else 0 := by
  have t : Tate.IsTate A (rep (κ := κ) χ) ((rep (κ := κ) χ).tate A) :=
    ⟨(mem_maximalIdeal _).1 hp, fun _ _ => (hχ.comp (continuous_decEquiv_symm v)).map (Algebra.linearMap A κ), rfl⟩
  obtain ⟨fd, e⟩ := t.finrank_contCocycles
  have hZ : Z1 A κ χ = (contCocycles A (rep (κ := κ) χ).lin ∅).map ((toLoc (v := v) (κ := κ)).symm : _ →ₗ[κ] _) := by
    ext h; rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_oneCocycles_iff_toLoc_mem]
  have pd : Dual.pDeg (F.K : Subgroup (𝔾 p)) v.place = v.place.locDeg F.G := if_pos hv
  rw [hZ, LinearEquiv.finrank_map_eq, e, finrank_invariants hp ψ, pd, Fintype.card_unit]
  exact ⟨inferInstance, by split_ifs <;> ring⟩


section gens
open Finset

omit [Fact p.Prime] in
theorem geom_mul {R : Type} [CommRing R] (x : R) (m n : ℕ) :
    ∑ i ∈ range (m * n), x ^ i = (∑ i ∈ range m, x ^ i) * ∑ j ∈ range n, (x ^ m) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_mul, ← pow_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, mul_comm]

omit [Fact p.Prime] in
theorem geom_mem {R : Type} [CommRing R] {I : Ideal R} (hp : (p : R) ∈ I) {c : R} (hc : c - 1 ∈ I) (a : ℕ) :
    ∑ i ∈ range (p ^ a), c ^ i ∈ I ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show p ^ (a + 1) = p ^ a * p from pow_succ p a, geom_mul, pow_succ]
    refine Ideal.mul_mem_mul ih ?_
    have hd : c ^ p ^ a - 1 ∈ I := by
      obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow c 1 (p ^ a)
      rw [one_pow] at e; rw [e]; exact I.mul_mem_right _ hc
    have : ∑ j ∈ range p, (c ^ p ^ a) ^ j - p = ∑ j ∈ range p, ((c ^ p ^ a) ^ j - 1 ^ j) := by
      simp [sum_sub_distrib]
    have m : ∑ j ∈ range p, ((c ^ p ^ a) ^ j - 1 ^ j) ∈ I := I.sum_mem fun j _ => by
      obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow (c ^ p ^ a) 1 j
      rw [e]; exact I.mul_mem_right _ hd
    rw [← this] at m
    simpa using I.add_mem m hp

omit [Fact p.Prime] in
theorem affine_pow {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] (c : R) (b : Q) (φ : Function.End Q)
    (hφ : ∀ x, φ x = c • x + b) (n : ℕ) (q : Q) : (φ ^ n) q = c ^ n • q + (∑ i ∈ range n, c ^ i) • b := by
  induction n generalizing q with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ]
    show (φ ^ n) (φ q) = _
    rw [ih, hφ, sum_range_succ, pow_succ]
    simp only [smul_add, smul_smul, add_smul]
    abel_nf


theorem mem_smul_top {N : Submodule A κ} {I : Ideal A} {y : N} (h : (y : κ) ∈ I • N) : y ∈ I • (⊤ : Submodule A N) := by
  have e : (I • (⊤ : Submodule A N)).map N.subtype = I • N := by rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [← e] at h
  obtain ⟨z, hz, e'⟩ := h
  rwa [← Subtype.ext e']

theorem eq_zero_of_gens (L : LocBasis v) [IsCNL A] (hp : (p : A) ∈ maximalIdeal A) {χ : Dec v →* A}
    (hχ : IsCont A χ) (h1 : ∀ g, χ g - 1 ∈ maximalIdeal A) {h : Dec v → κ} (hh : h ∈ Z1 A κ χ)
    (hs : h L.s = 0) (hg : ∀ i, h (L.g i) = 0) : h = 0 := by
  obtain ⟨m, N, fg, hN, hc⟩ := id hh
  have : Module.Finite A N := Module.Finite.iff_fg.2 fg
  let h' : Dec v → N := fun t => ⟨h t, hN t⟩
  have hm (g g') : h' (g * g') = h' g + χ g • h' g' := Subtype.ext (by simp [h', m, Algebra.smul_def])
  have h1' : h' 1 = 0 := Subtype.ext (by have := m 1 1; simp at this; simpa [h'] using this)
  have key (k : ℕ) (g : Dec v) : h' g ∈ maximalIdeal A ^ k • (⊤ : Submodule A N) := by
    let P := maximalIdeal A ^ k • (⊤ : Submodule A N)
    have kill {x : A} (hx : x ∈ maximalIdeal A ^ k) (q : N ⧸ P) : x • q = 0 := by
      induction q using Submodule.Quotient.induction_on with
      | H y => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact Submodule.smul_mem_smul hx trivial
    let f : Dec v →* Function.End (N ⧸ P) :=
      { toFun := fun g q => χ g • q + Submodule.Quotient.mk (h' g)
        map_one' := funext fun q => by simp [h1']; rfl
        map_mul' := fun g g' => funext fun q => by
          show _ = χ g • (χ g' • q + _) + _
          rw [hm, map_mul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, smul_add, smul_smul]; abel }
    let f' : Dec v →* Function.End (N ⧸ P) :=
      { toFun := fun g q => χ g • q
        map_one' := funext fun q => by simp; rfl
        map_mul' := fun g g' => funext fun q => by
          show _ = χ g • χ g' • q
          rw [map_mul, smul_smul] }
    have ev (g : Dec v) : ∀ᶠ g' in nhds g, (∀ q : N ⧸ P, χ g' • q = χ g • q) ∧
        (Submodule.Quotient.mk (h' g') : N ⧸ P) = Submodule.Quotient.mk (h' g) := by
      filter_upwards [ArtinAllFieldsProofs.ErasingSubstitution.isCont_eventually hχ k g, hc k g] with g' a b'
      rw [ringJacobson_eq_maximalIdeal] at b'
      refine ⟨fun q => ?_, ?_⟩
      · rw [← sub_eq_zero, ← sub_smul]; exact kill a q
      · rw [Submodule.Quotient.eq]
        exact mem_smul_top (N := N) (y := h' g' - h' g) (by simpa [h'] using b')
    have lc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [ev g] with g' e
      funext q
      show χ g' • q + _ = χ g • q + _
      rw [e.1, e.2]
    have lc' : IsLocallyConstant f' := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [ev g] with g' e
      funext q
      exact e.1 q
    have e3 (g : Dec v) (q : N ⧸ P) : χ g ^ p ^ k • q = q := by
      have pw : χ g ^ p ^ k - 1 ∈ maximalIdeal A ^ k := by
        have := ArtinAllFieldsProofs.ErasingSubstitution.one_add_pow_sub_one_mem hp (h1 g) k
        rw [add_sub_cancel] at this
        exact Ideal.pow_le_pow_right (Nat.le_succ k) this
      have := kill pw q
      rwa [sub_smul, one_smul, sub_eq_zero] at this
    have ex (g : Dec v) : f g ^ p ^ k = 1 := by
      funext q
      rw [affine_pow (χ g) (Submodule.Quotient.mk (h' g)) (f g) (fun x => rfl), kill (geom_mem hp (h1 g) k), add_zero, e3]
      rfl
    have ex' (g : Dec v) : f' g ^ p ^ k = 1 := by
      funext q
      rw [affine_pow (χ g) 0 (f' g) (fun x => by rw [add_zero]; rfl), smul_zero, add_zero, e3]
      rfl
    have hs' : h' L.s = 0 := Subtype.ext hs
    have hg' (i) : h' (L.g i) = 0 := Subtype.ext (hg i)
    have eq := ArtinAllFieldsProofs.ErasingSubstitution.LocBasis.hom_eq L f f' lc lc' ex ex'
      (funext fun q => by show χ L.s • q + Submodule.Quotient.mk (h' L.s) = χ L.s • q; rw [hs']; simp)
      (fun i => funext fun q => by show χ (L.g i) • q + Submodule.Quotient.mk (h' (L.g i)) = χ (L.g i) • q; rw [hg']; simp)
    have := congrFun (DFunLike.congr_fun eq g) 0
    change χ g • (0 : N ⧸ P) + _ = χ g • (0 : N ⧸ P) at this
    rw [smul_zero, zero_add, Submodule.Quotient.mk_eq_zero] at this
    exact this
  funext g
  have hb : h' g ∈ ⨅ k, maximalIdeal A ^ k • (⊤ : Submodule A N) := Submodule.mem_iInf _ |>.2 fun k => key k g
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at hb
  exact congrArg Subtype.val ((Submodule.mem_bot A).1 hb)

end gens


def ev (L : LocBasis v) (χ : Dec v →* A) : Z1 A κ χ →ₗ[κ] (Option (Fin (v.place.locDeg F.G + 1)) → κ) where
  toFun h o := o.elim (h.1 L.s) fun i => h.1 (L.g i)
  map_add' a b := funext fun o => by cases o <;> rfl
  map_smul' c a := funext fun o => by cases o <;> rfl

theorem one_pos (hv : Wild v) (L : LocBasis v) [IsCNL A] (hp : (p : A) ∈ maximalIdeal A) {χ : Dec v →* A}
    (hχ : IsCont A χ) (h1 : ∀ g, χ g - 1 ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) :
    ∃ l : (Option (Fin (v.place.locDeg F.G + 1)) → κ) →ₗ[κ] κ,
      (∀ c, (∃ h ∈ Z1 A κ χ, h L.s = c none ∧ ∀ i, h (L.g i) = c (some i)) ↔ l c = 0) ∧ (l = 0 ↔ IsEps ψ χ κ) := by
  obtain ⟨fd, hZ⟩ := finrank_oneCocycles (κ := κ) hv hp χ hχ ψ
  have inj : Function.Injective (ev (κ := κ) L χ) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro h hk
    have hk := LinearMap.mem_ker.1 hk
    refine (Submodule.mem_bot κ).2 (Subtype.ext (eq_zero_of_gens L hp hχ h1 h.2 (congrFun hk none) fun i => congrFun hk (some i)))
  have hW : finrank κ (LinearMap.range (ev (κ := κ) L χ)) = v.place.locDeg F.G + 1 + if IsEps ψ χ κ then 1 else 0 := by
    rw [LinearMap.finrank_range_of_inj inj, hZ]
  have hV : finrank κ (Option (Fin (v.place.locDeg F.G + 1)) → κ) = v.place.locDeg F.G + 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
  have mem (c) : (∃ h ∈ Z1 A κ χ, h L.s = c none ∧ ∀ i, h (L.g i) = c (some i)) ↔ c ∈ LinearMap.range (ev (κ := κ) L χ) := by
    constructor
    · rintro ⟨h, hh, a, b⟩
      exact ⟨⟨h, hh⟩, funext fun o => by cases o; exacts [a, b _]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h.1, h.2, rfl, fun _ => rfl⟩
  by_cases he : IsEps ψ χ κ
  · rw [if_pos he] at hW
    have top : LinearMap.range (ev (κ := κ) L χ) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hW, hV])
    exact ⟨0, fun c => by simp [mem, top], by simp [he]⟩
  · rw [if_neg he, add_zero] at hW
    have lt : LinearMap.range (ev (κ := κ) L χ) < ⊤ := lt_top_iff_ne_top.2 fun t => by
      rw [t, finrank_top, hV] at hW; omega
    obtain ⟨l, hl, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
    have rk : finrank κ (LinearMap.ker l) = v.place.locDeg F.G + 1 := by
      have r := LinearMap.finrank_range_add_finrank_ker l
      have : LinearMap.range l = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
        rw [Module.finrank_self, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
        exact hl
      rw [this, finrank_top, Module.finrank_self, hV] at r
      omega
    have eq := Submodule.eq_of_le_of_finrank_eq le (by rw [hW, rk])
    exact ⟨l, fun c => by rw [mem, eq, LinearMap.mem_ker], by simp [hl, he]⟩

theorem isEps_iff_of_charP [IsCNL A] (hp0 : (p : κ) = 0) (ψ : ℤ_[p] →+* A) (χ : Dec v →* A) :
    IsEps ψ χ κ ↔ ∀ g : Dec v, algebraMap A κ (χ g) = 1 := by
  have e (g : Dec v) : algebraMap A κ (ψ (F.ε g.1)) = 1 := by
    obtain ⟨c, hc⟩ := F.mu g.1.1 g.1.2
    have : (F.ε g.1 : ℤ_[p]) = 1 + p * c := by
      rw [← hc]; simp [Fld.ε]
    rw [this, map_add, map_one, map_mul, map_natCast, map_add, map_one, map_mul, map_natCast, hp0, zero_mul, add_zero]
  simp only [IsEps, e]

end ArtinAllFieldsProofs.LocalErasingSmoothness
