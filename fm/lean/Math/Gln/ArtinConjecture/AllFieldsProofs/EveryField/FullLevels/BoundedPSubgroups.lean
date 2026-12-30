import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.EventuallyFullOrder

namespace QGrp

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_gt_sub_one_mulVec_mem {F : Type*} [Field F] [Finite F] (hpF : (p : F) = 0) {n : ℕ}
    (Q : Subgroup (Matrix (Fin n) (Fin n) F)ˣ) (hQ : IsPGroup p Q)
    (W : Submodule F (Fin n → F))
    (hW : ∀ q ∈ Q, ∀ v ∈ W, (q : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W) (hne : W ≠ ⊤) :
    ∃ W' : Submodule F (Fin n → F), W < W' ∧
      ∀ q ∈ Q, ∀ v ∈ W', ((q : Matrix (Fin n) (Fin n) F) - 1) *ᵥ v ∈ W := by
  classical
  let f : Q → ((Fin n → F) ⧸ W) →ₗ[F] ((Fin n → F) ⧸ W) := fun q =>
    W.mapQ W (Matrix.toLin' ((q : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F))
      (fun v hv => by simpa [Submodule.mem_comap, Matrix.toLin'_apply] using hW q q.2 v hv)
  have hf : ∀ (q : Q) (v : Fin n → F),
      f q (W.mkQ v) = W.mkQ (((q : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *ᵥ v) := by
    intro q v; simp [f, Matrix.toLin'_apply]
  letI act : MulAction Q ((Fin n → F) ⧸ W) :=
    { smul := fun q x => f q x
      one_smul := by
        intro x
        obtain ⟨v, rfl⟩ := W.mkQ_surjective x
        show f 1 (W.mkQ v) = W.mkQ v
        rw [hf]; simp
      mul_smul := by
        intro a b x
        obtain ⟨v, rfl⟩ := W.mkQ_surjective x
        show f (a * b) (W.mkQ v) = f a (f b (W.mkQ v))
        rw [hf, hf, hf]; simp [Matrix.mulVec_mulVec] }
  have hsmul : ∀ (q : Q) (v : Fin n → F),
      q • W.mkQ v = W.mkQ (((q : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *ᵥ v) := hf
  haveI : Finite ((Fin n → F) ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  obtain ⟨v, hvW⟩ : ∃ v, v ∉ W := by
    by_contra h; simp only [not_exists, not_not] at h; exact hne (eq_top_iff.2 fun v _ => h v)
  have hx : W.mkQ v ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hvW
  have hpx : p • W.mkQ v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul F, hpF, zero_smul]
  have hdvd : p ∣ Nat.card ((Fin n → F) ⧸ W) := by
    rw [← addOrderOf_eq_prime hpx hx]; exact addOrderOf_dvd_natCard _
  have h0 : (0 : (Fin n → F) ⧸ W) ∈ MulAction.fixedPoints Q ((Fin n → F) ⧸ W) := by
    intro q; show f q 0 = 0; exact map_zero _
  obtain ⟨b, hb, hb0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hdvd h0
  obtain ⟨v0, rfl⟩ := W.mkQ_surjective b
  have hv0 : v0 ∉ W := by
    intro h; apply hb0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 h]
  have hfix : ∀ q ∈ Q, (q : Matrix (Fin n) (Fin n) F) *ᵥ v0 - v0 ∈ W := by
    intro q hq
    have h1 : (⟨q, hq⟩ : Q) • W.mkQ v0 = W.mkQ v0 := hb ⟨q, hq⟩
    rw [hsmul, Submodule.mkQ_apply, Submodule.mkQ_apply] at h1
    exact (Submodule.Quotient.eq W).1 h1
  refine ⟨W ⊔ Submodule.span F {v0}, ?_, ?_⟩
  · refine lt_of_le_of_ne le_sup_left ?_
    intro h
    apply hv0
    rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v0)
  · intro q hq v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have e : ((q : Matrix (Fin n) (Fin n) F) - 1) *ᵥ (y + a • v0)
        = ((q : Matrix (Fin n) (Fin n) F) *ᵥ y - y)
          + a • ((q : Matrix (Fin n) (Fin n) F) *ᵥ v0 - v0) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]; abel
    rw [e]
    exact W.add_mem (W.sub_mem (hW q hq y hy) hy) (W.smul_mem a (hfix q hq))

theorem prod_mulVec_mem {F : Type*} [Field F] [Finite F] (hpF : (p : F) = 0) {n : ℕ}
    (Q : Subgroup (Matrix (Fin n) (Fin n) F)ˣ) (hQ : IsPGroup p Q) :
    ∀ (c : ℕ) (W : Submodule F (Fin n → F)),
      (∀ q ∈ Q, ∀ v ∈ W, (q : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W) →
      n ≤ Module.finrank F W + c → ∀ l : List (Matrix (Fin n) (Fin n) F)ˣ, (∀ q ∈ l, q ∈ Q) →
        c ≤ l.length → ∀ v, (l.map (fun q : (Matrix (Fin n) (Fin n) F)ˣ => (q : Matrix (Fin n) (Fin n) F) - 1)).prod *ᵥ v ∈ W := by
  intro c
  induction c with
  | zero =>
    intro W _ hn l _ _ v
    have hfr : Module.finrank F W = Module.finrank F (Fin n → F) := by
      apply le_antisymm (Submodule.finrank_le W); simpa using hn
    rw [Submodule.eq_top_of_finrank_eq hfr]; trivial
  | succ c ih =>
    intro W hW hn l hl hc v
    by_cases htop : W = ⊤
    · rw [htop]; trivial
    obtain ⟨W', hlt, hW'⟩ := exists_gt_sub_one_mulVec_mem hpF Q hQ W hW htop
    have hW'inv : ∀ q ∈ Q, ∀ v ∈ W', (q : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W' := by
      intro q hq v hv
      have e : (q : Matrix (Fin n) (Fin n) F) *ᵥ v
          = v + ((q : Matrix (Fin n) (Fin n) F) - 1) *ᵥ v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      rw [e]; exact W'.add_mem hv (hlt.le (hW' q hq v hv))
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    cases l with
    | nil => simp at hc
    | cons q l' =>
      have hq : q ∈ Q := hl q (List.mem_cons_self ..)
      have hl' : ∀ q ∈ l', q ∈ Q := fun q' h => hl q' (List.mem_cons_of_mem _ h)
      have h1 := ih W' hW'inv (by omega) l' hl' (by simp at hc; omega) v
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact hW' q hq _ h1

theorem prod_sub_one_eq_zero_of_finite {F : Type*} [Field F] [Finite F] (hpF : (p : F) = 0)
    {n : ℕ} (Q : Subgroup (Matrix (Fin n) (Fin n) F)ˣ) (hQ : IsPGroup p Q)
    (l : List (Matrix (Fin n) (Fin n) F)ˣ) (hl : ∀ q ∈ l, q ∈ Q) (hlen : n ≤ l.length) :
    (l.map (fun q : (Matrix (Fin n) (Fin n) F)ˣ => (q : Matrix (Fin n) (Fin n) F) - 1)).prod = 0 := by
  have h := prod_mulVec_mem hpF Q hQ n ⊥
    (by intro q _ v hv; rw [(Submodule.mem_bot F).1 hv, Matrix.mulVec_zero]; exact zero_mem _)
    (Nat.le_add_left _ _) l hl hlen
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
  exact (Submodule.mem_bot F).1 (h v)

theorem prod_sub_one_eq_zero {κ : Type} [Field κ] [CharP κ p] {m : ℕ}
    (H : Subgroup (Matrix (Fin m) (Fin m) κ)ˣ) (hH : IsPGroup p H)
    (l : List (Matrix (Fin m) (Fin m) κ)ˣ) (hl : ∀ g ∈ l, g ∈ H) (hlen : m ≤ l.length) :
    (l.map (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => (g : Matrix (Fin m) (Fin m) κ) - 1)).prod = 0 := by
  classical
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  by_contra hw
  obtain ⟨a, b, hab⟩ : ∃ a b,
      (l.map (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => (g : Matrix (Fin m) (Fin m) κ) - 1)).prod a b ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (Matrix.ext h)
  let X : Finset (Matrix (Fin m) (Fin m) κ)ˣ := l.toFinset
  let E : Finset κ := X.biUnion (fun g =>
    Finset.univ.image (fun ij : Fin m × Fin m => (g : Matrix (Fin m) (Fin m) κ) ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin m × Fin m =>
      ((g⁻¹ : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ) ij.1 ij.2))
  let R : Subalgebra (ZMod p) κ := Algebra.adjoin (ZMod p) (E : Set κ)
  have hmem1 : ∀ g ∈ X, ∀ i j, (g : Matrix (Fin m) (Fin m) κ) i j ∈ R := fun g hg i j =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, hg,
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩))
  have hmem2 : ∀ g ∈ X, ∀ i j,
      ((g⁻¹ : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ) i j ∈ R := fun g hg i j =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, hg,
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩))
  let ι : R →+* κ := (Subalgebra.val R).toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  let ιM : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) κ := ι.mapMatrix
  have hιM : Function.Injective ιM := by
    intro A B h
    refine Matrix.ext fun i j => ?_
    exact hι (congrFun (congrFun h i) j)
  have hlift : ∀ g ∈ X, ∃ u : (Matrix (Fin m) (Fin m) R)ˣ,
      ιM (u : Matrix (Fin m) (Fin m) R) = (g : Matrix (Fin m) (Fin m) κ) := by
    intro g hg
    let A : Matrix (Fin m) (Fin m) R := fun i j => ⟨(g : Matrix (Fin m) (Fin m) κ) i j, hmem1 g hg i j⟩
    let B : Matrix (Fin m) (Fin m) R := fun i j =>
      ⟨((g⁻¹ : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ) i j, hmem2 g hg i j⟩
    have hA : ιM A = (g : Matrix (Fin m) (Fin m) κ) := Matrix.ext fun i j => rfl
    have hB : ιM B = ((g⁻¹ : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ) :=
      Matrix.ext fun i j => rfl
    refine ⟨⟨A, B, hιM ?_, hιM ?_⟩, hA⟩
    · rw [map_mul, hA, hB, map_one, Units.mul_inv]
    · rw [map_mul, hA, hB, map_one, Units.inv_mul]
  choose! L hL using hlift
  let Φι : (Matrix (Fin m) (Fin m) R)ˣ →* (Matrix (Fin m) (Fin m) κ)ˣ := Units.map ιM.toMonoidHom
  have hΦι : ∀ u, ((Φι u : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ)
      = ιM (u : Matrix (Fin m) (Fin m) R) := fun u => rfl
  have hΦinj : Function.Injective Φι := by
    intro u v h
    apply Units.ext
    apply hιM
    rw [← hΦι, ← hΦι, h]
  let QR : Subgroup (Matrix (Fin m) (Fin m) R)ˣ := Subgroup.closure (L '' (X : Set _))
  have hQRH : QR ≤ H.comap Φι := by
    rw [Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    have e : Φι (L g) = g := Units.ext (by rw [hΦι]; exact hL g hg)
    show Φι (L g) ∈ H
    rw [e]; exact hl g (List.mem_toFinset.1 (Finset.mem_coe.1 hg))
  have hQR : IsPGroup p QR := by
    intro x
    obtain ⟨k, hk⟩ := hH ⟨Φι x, hQRH x.2⟩
    refine ⟨k, Subtype.ext ?_⟩
    apply hΦinj
    have hk' := congrArg Subtype.val hk
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at hk'
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one, map_pow, map_one]
    exact hk'

  let Wh : Matrix (Fin m) (Fin m) R :=
    (l.map (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => ((L g : (Matrix (Fin m) (Fin m) R)ˣ) :
      Matrix (Fin m) (Fin m) R) - 1)).prod
  have hWh : ιM Wh =
      (l.map (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => (g : Matrix (Fin m) (Fin m) κ) - 1)).prod := by
    simp only [Wh, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp_apply, map_sub, map_one]
    rw [hL g (List.mem_toFinset.2 hg)]
  have hc : Wh a b ≠ 0 := by
    intro h; apply hab; rw [← hWh]
    show ι (Wh a b) = 0
    rw [h, map_zero]
  haveI : Algebra.FiniteType (ZMod p) R := (Subalgebra.fg_iff_finiteType R).1 (Subalgebra.fg_adjoin_finset E)
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ZMod p)
  have hbot : (⊥ : Ideal R).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hcj : Wh a b ∉ (⊥ : Ideal R).jacobson := by
    rw [hbot, Ideal.mem_bot]; exact hc
  obtain ⟨𝔪, h𝔪max, h𝔪⟩ : ∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ Wh a b ∉ 𝔪 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    apply hcj
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro J ⟨-, hJ⟩
    exact h J hJ
  haveI := h𝔪max
  letI : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  haveI : Algebra.FiniteType (ZMod p) (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod p) 𝔪) (Ideal.Quotient.mkₐ_surjective _ _)
  haveI : Module.Finite (ZMod p) (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing (ZMod p) (R ⧸ 𝔪)
  haveI : Finite (R ⧸ 𝔪) := Module.finite_of_finite (ZMod p)
  have hpF : (p : R ⧸ 𝔪) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (R ⧸ 𝔪)) p, ZMod.natCast_self, map_zero]
  let π : R →+* R ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  let πM : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) (R ⧸ 𝔪) := π.mapMatrix
  let Φπ : (Matrix (Fin m) (Fin m) R)ˣ →* (Matrix (Fin m) (Fin m) (R ⧸ 𝔪))ˣ := Units.map πM.toMonoidHom
  have key := prod_sub_one_eq_zero_of_finite hpF (QR.map Φπ) (hQR.map Φπ)
    (l.map (fun g => Φπ (L g)))
    (by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      exact Subgroup.mem_map_of_mem Φπ
        (Subgroup.subset_closure ⟨g, Finset.mem_coe.2 (List.mem_toFinset.2 hg), rfl⟩))
    (by simpa using hlen)
  have h2 : πM Wh = 0 := by
    rw [← key]
    simp only [Wh, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    show πM ((L g : Matrix (Fin m) (Fin m) R) - 1)
      = Units.val (Φπ (L g)) - 1
    rw [map_sub, map_one]
    rfl
  apply h𝔪
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact congrFun (congrFun h2 a) b

end QGrp

theorem exists_card_bound (p m d : ℕ) [Fact p.Prime] : ∃ B : ℕ, ∀ (κ : Type) [Field κ] [CharP κ p]
    (H : Subgroup (Matrix (Fin m) (Fin m) κ)ˣ), IsPGroup p H →
    (∃ s : Finset (Matrix (Fin m) (Fin m) κ)ˣ, s.card ≤ d ∧ Subgroup.closure (s : Set (Matrix (Fin m) (Fin m) κ)ˣ) = H) →
    Finite H ∧ Nat.card H ≤ B := by
  refine ⟨p ^ (∑ k ∈ Finset.range m, d ^ k), ?_⟩
  intro κ _ _ H hH hgen
  classical
  obtain ⟨s, hs, hsH⟩ := hgen
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  let Y : Finset (Matrix (Fin m) (Fin m) κ) := s.image (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => (g : Matrix (Fin m) (Fin m) κ) - 1)
  let Wd : Finset (Matrix (Fin m) (Fin m) κ) := (Finset.range m).biUnion (fun k =>
    (Finset.univ : Finset (Fin k → Y)).image
      (fun f => (List.ofFn (fun i => ((f i : Y) : Matrix (Fin m) (Fin m) κ))).prod))
  have hWd : Wd.card ≤ ∑ k ∈ Finset.range m, d ^ k := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_left ((Finset.card_image_le).trans hs) k
  have hYs : ∀ y ∈ Y, ∃ g ∈ s, (g : Matrix (Fin m) (Fin m) κ) - 1 = y := fun y hy =>
    Finset.mem_image.1 hy
  choose! G hGs hG using hYs
  have hcl : ∀ x ∈ Submonoid.closure (Y : Set (Matrix (Fin m) (Fin m) κ)),
      x ∈ Submodule.span (ZMod p) (Wd : Set (Matrix (Fin m) (Fin m) κ)) := by
    intro x hx
    obtain ⟨L, hLY, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    by_cases hlen : m ≤ L.length
    · have hL : (L.map G).map
          (fun g : (Matrix (Fin m) (Fin m) κ)ˣ => (g : Matrix (Fin m) (Fin m) κ) - 1) = L := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id L]
        apply List.map_congr_left
        intro y hy
        exact hG y (hLY y hy)
      have h0 := QGrp.prod_sub_one_eq_zero H hH (L.map G) (by
          intro g hg
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
          rw [← hsH]; exact Subgroup.subset_closure (hGs y (hLY y hy)))
        (by simpa using hlen)
      rw [hL] at h0
      rw [h0]; exact zero_mem _
    · apply Submodule.subset_span
      refine Finset.mem_biUnion.2 ⟨L.length, Finset.mem_range.2 (by omega),
        Finset.mem_image.2 ⟨fun i => ⟨L.get i, hLY _ (List.get_mem ..)⟩, Finset.mem_univ _, ?_⟩⟩
      simp
  let A : Subalgebra (ZMod p) (Matrix (Fin m) (Fin m) κ) := Algebra.adjoin (ZMod p) (Y : Set _)
  have hAW : ∀ x ∈ A, x ∈ Submodule.span (ZMod p) (Wd : Set (Matrix (Fin m) (Fin m) κ)) := by
    intro x hx
    have hx' : x ∈ Subalgebra.toSubmodule A := hx
    rw [Algebra.adjoin_eq_span] at hx'
    exact (Submodule.span_le.2 fun y hy => hcl y hy) hx'
  have hHA : ∀ h ∈ H, (h : Matrix (Fin m) (Fin m) κ) ∈ A := by
    intro h hh
    rw [← hsH] at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg =>
      have e : (g : Matrix (Fin m) (Fin m) κ) = ((g : Matrix (Fin m) (Fin m) κ) - 1) + 1 := by abel
      rw [e]
      exact A.add_mem (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, Finset.mem_coe.1 hg, rfl⟩)))
        A.one_mem
    | one => simpa using A.one_mem
    | mul x y _ _ hx hy => simpa using A.mul_mem hx hy
    | inv x hx ihx =>
      have hxH : x ∈ H := hsH ▸ hx
      obtain ⟨k, hk⟩ := hH ⟨x, hxH⟩
      have hk' : x ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
      have hinv : x⁻¹ = x ^ (p ^ k - 1) := by
        rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), hk']
      rw [hinv, Units.val_pow_eq_pow_val]
      exact A.pow_mem ihx _
  let ψ : (Wd → ZMod p) → Matrix (Fin m) (Fin m) κ := fun f => ∑ w : Wd, f w • (w : Matrix (Fin m) (Fin m) κ)
  have hψ : ∀ h ∈ H, (h : Matrix (Fin m) (Fin m) κ) ∈ Set.range ψ := by
    intro h hh
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 (hAW _ (hHA h hh))
    refine ⟨fun w => f w, ?_⟩
    simp only [ψ]
    rw [Finset.sum_coe_sort Wd (fun w => f w • w)]
    exact hf
  let φ : H → Set.range ψ := fun h =>
    ⟨((h : (Matrix (Fin m) (Fin m) κ)ˣ) : Matrix (Fin m) (Fin m) κ), hψ h h.2⟩
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val hxy
  refine ⟨Finite.of_injective φ hφ, ?_⟩
  calc Nat.card H ≤ Nat.card (Set.range ψ) := Nat.card_le_card_of_injective φ hφ
    _ ≤ Nat.card (Wd → ZMod p) :=
      Nat.card_le_card_of_surjective (Set.rangeFactorization ψ) Set.rangeFactorization_surjective
    _ = p ^ Wd.card := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ p ^ (∑ k ∈ Finset.range m, d ^ k) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hWd

end ArtinAllFieldsProofs.EventuallyFullOrder
