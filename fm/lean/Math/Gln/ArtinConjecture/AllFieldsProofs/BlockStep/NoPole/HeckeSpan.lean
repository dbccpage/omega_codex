import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [Algebra O k] [IsFractionRing O k]

namespace HeckeSpanOfLetters

section Cancel
variable {G : Type} [CommGroup G] [TopologicalSpace G]

omit [Fact p.Prime] [CA.IsCNL O] [PComplete p O] [IsDomain O] in
theorem eq_zero_of_integral [IsFiniteZpModule p G] {x : Iwasawa O G} (hx : ∀ l : LocallyConstant G ℤ, integral x l = 0) : x = 0 := by
  apply (integral_bijective (B := O) (G := G)).1
  ext l
  rw [hx l]
  exact ((Kernel.int (p := p) O l).map_zero).symm

omit [Fact p.Prime] [CA.IsCNL O] [PComplete p O] [IsDomain O] in
theorem integral_smul_of [IsFiniteZpModule p G] (l : LocallyConstant G ℤ) (g : G) (r : O) (x : Iwasawa O G) :
    integral (of O g * (algebraMap O (Iwasawa O G) r * x)) l = r * integral x (Integral.shift l g) := by
  have := Kernel.int_of_mul (p := p) (A := O) l g (algebraMap O (Iwasawa O G) r * x)
  rw [Kernel.int_apply, Kernel.int_apply] at this
  rw [this, ← Algebra.smul_def]
  exact (Kernel.int (p := p) O (Integral.shift l g)).map_smul r x

omit [Fact p.Prime] [CA.IsCNL O] [PComplete p O] [IsDomain O] in
theorem integral_sum [IsFiniteZpModule p G] {ι : Type} (s : Finset ι) (x : ι → Iwasawa O G) (l : LocallyConstant G ℤ) :
    integral (∑ i ∈ s, x i) l = ∑ i ∈ s, integral (x i) l :=
  map_sum (Kernel.int (p := p) O l) x s

omit [Fact p.Prime] [CA.IsCNL O] [PComplete p O] [IsFractionRing O k] in
theorem aeval_of_ne_zero [IsFiniteZpModule p G] [IsDomain (Iwasawa O G)] {γ : G} (hγ : γ ≠ 1) {r : Polynomial O} (ne : r ≠ 0) :
    Polynomial.aeval (of O γ) r ≠ 0 := by
  obtain ⟨r', e', n'⟩ := r.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 1
  rw [e', map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ fun z => hγ (of_injective (p := p) (A := O) (by simpa [sub_eq_zero] using z)))
    fun z => n' (Polynomial.dvd_iff_isRoot.2 (by simpa [← Polynomial.aeval_algHom_apply] using congrArg (aug O G) z))

omit [Fact p.Prime] [CA.IsCNL O] [PComplete p O] in
theorem cancel [IsFiniteZpModule p G] [IsDomain (Iwasawa O G)] {n : ℕ} (γ : G) (hγ : γ ≠ 1) (V : Submodule k (Matrix (Fin h) (Fin h) k))
    (a : Fin (n + 1) → Matrix (Fin h) (Fin h) k) (ha : ∀ i, ∀ x ∈ V, a i * x ∈ V) (a0 : a 0 = 1)
    (Zm : Matrix (Fin h) (Fin h) (Iwasawa O G))
    (hrel : ∀ l : LocallyConstant G ℤ,
      ∑ i, a i * Zm.map (fun μ => algebraMap O k (integral μ (Integral.shift l (γ ^ i.1)))) ∈ V)
    (l : LocallyConstant G ℤ) : Zm.map (fun μ => algebraMap O k (integral μ l)) ∈ V := by
  classical
  let ev : LocallyConstant G ℤ → Matrix (Fin h) (Fin h) k := fun l => Zm.map (fun μ => algebraMap O k (integral μ l))
  let d := Module.finrank k (Matrix (Fin h) (Fin h) k ⧸ V)
  let bQ : Module.Basis (Fin d) k (Matrix (Fin h) (Fin h) k ⧸ V) := Module.finBasis k _
  let L : Fin (n + 1) → (Matrix (Fin h) (Fin h) k ⧸ V) →ₗ[k] (Matrix (Fin h) (Fin h) k ⧸ V) :=
    fun i => V.mapQ V (LinearMap.mulLeft k (a i)) (fun x hx => ha i x hx)
  let ρ : Fin (n + 1) → Matrix (Fin d) (Fin d) k := fun i => LinearMap.toMatrix bQ bQ (L i)
  let c : LocallyConstant G ℤ → Fin d → k := fun l => bQ.repr (V.mkQ (ev l))
  have rel : ∀ l, ∑ i, (ρ i).mulVec (c (Integral.shift l (γ ^ i.1))) = 0 := by
    intro l
    have h1 : V.mkQ (∑ i, a i * ev (Integral.shift l (γ ^ i.1))) = 0 := (Submodule.Quotient.mk_eq_zero V).2 (hrel l)
    rw [map_sum] at h1
    have h2 : ∀ i, V.mkQ (a i * ev (Integral.shift l (γ ^ i.1))) = L i (V.mkQ (ev (Integral.shift l (γ ^ i.1)))) := fun i => rfl
    simp only [h2] at h1
    have h3 := congrArg (fun q => ⇑(bQ.repr q)) h1
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finsupp.coe_zero] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => LinearMap.toMatrix_mulVec_repr bQ bQ (L i) _
  let β : Fin d → Fin h → Fin h → k := fun b j j' => bQ.repr (V.mkQ (Matrix.single j j' (1 : k))) b
  have hc : ∀ l b, c l b = ∑ j, ∑ j', algebraMap O k (integral (Zm j j') l) * β b j j' := by
    intro l b
    have hev : ev l = ∑ j, ∑ j', algebraMap O k (integral (Zm j j') l) • Matrix.single j j' (1 : k) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (ev l)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rfl
    simp only [c, β, hev, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  obtain ⟨⟨e, he⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O)
    (Finset.univ : Finset ((Fin d × Fin h × Fin h) ⊕ (Fin (n + 1) × Fin d × Fin d)))
    (Sum.elim (fun t => β t.1 t.2.1 t.2.2) (fun t => ρ t.1 t.2.1 t.2.2))
  have e0 : e ≠ 0 := nonZeroDivisors.ne_zero he
  have ek : algebraMap O k e ≠ 0 := fun z => e0 (IsFractionRing.injective O k (by rw [z, map_zero]))
  choose f hf using fun t => RingHom.mem_rangeS.1 (hint t (Finset.mem_univ t))
  let β' : Fin d → Fin h → Fin h → O := fun b j j' => f (Sum.inl (b, j, j'))
  let ρ' : Fin (n + 1) → Matrix (Fin d) (Fin d) O := fun i b b' => f (Sum.inr (i, b, b'))
  have hβ' : ∀ b j j', algebraMap O k (β' b j j') = algebraMap O k e * β b j j' := fun b j j' => by
    rw [hf (Sum.inl (b, j, j')), Algebra.smul_def]; rfl
  have hρ' : ∀ i b b', algebraMap O k (ρ' i b b') = algebraMap O k e * ρ i b b' := fun i b b' => by
    rw [hf (Sum.inr (i, b, b')), Algebra.smul_def]; rfl
  let y : Fin d → Iwasawa O G := fun b => ∑ j, ∑ j', algebraMap O (Iwasawa O G) (β' b j j') * Zm j j'
  have hy : ∀ l b, algebraMap O k (integral (y b) l) = algebraMap O k e * c l b := by
    intro l b
    have h1 : integral (y b) l = ∑ j, ∑ j', β' b j j' * integral (Zm j j') l := by
      simp only [y, integral_sum (p := p)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [← Algebra.smul_def]
      exact (Kernel.int (p := p) O l).map_smul _ _
    rw [h1, hc l b, Finset.mul_sum]
    simp only [map_sum, map_mul, hβ']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  let P : Matrix (Fin d) (Fin d) (Iwasawa O G) := ∑ i, (of O γ) ^ i.1 • (ρ' i).map (algebraMap O (Iwasawa O G))
  have hPy : P.mulVec y = 0 := by
    funext b
    apply eq_zero_of_integral (p := p)
    intro l
    apply IsFractionRing.injective O k
    rw [map_zero]
    have h1 : P.mulVec y b = ∑ b', ∑ i, of O (γ ^ i.1) * (algebraMap O (Iwasawa O G) (ρ' i b b') * y b') := by
      simp only [Matrix.mulVec, dotProduct, P, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Finset.sum_mul, map_pow]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, integral_sum (p := p)]
    simp only [integral_sum (p := p), integral_smul_of (p := p), map_sum, map_mul, hρ', hy]
    have h2 := congrFun (rel l) b
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h2
    rw [Finset.sum_comm]
    calc _ = algebraMap O k e * algebraMap O k e * ∑ i, ∑ b', ρ i b b' * c (Integral.shift l (γ ^ i.1)) b' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => ?_
            ring
      _ = 0 := by rw [h2, mul_zero]
  let Pol : Matrix (Fin d) (Fin d) (Polynomial O) := ∑ i, (Polynomial.X ^ i.1 : Polynomial O) • (ρ' i).map Polynomial.C
  have hPol : P = (Polynomial.aeval (of O γ)).toRingHom.mapMatrix Pol := by
    ext b b'
    simp only [P, Pol, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  have hρ0 : ρ 0 = 1 := by
    have : L 0 = LinearMap.id := by
      simp only [L, a0, LinearMap.mulLeft_one]
      exact Submodule.mapQ_id V _
    simp only [ρ, this, LinearMap.toMatrix_id]
  have hρ'0 : ρ' 0 = e • (1 : Matrix (Fin d) (Fin d) O) := by
    ext b b'
    apply IsFractionRing.injective O k
    rw [hρ', hρ0, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hPol0 : Pol.det ≠ 0 := by
    intro z
    have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : O)) Pol
    rw [z, map_zero] at h1
    have h2 : (Polynomial.evalRingHom (0 : O)).mapMatrix Pol = ρ' 0 := by
      ext b b'
      simp only [Pol, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        Polynomial.coe_evalRingHom]
      rw [Fin.sum_univ_succ]
      simp
    rw [h2, hρ'0, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact pow_ne_zero _ e0 h1.symm
  have hdet : P.det ≠ 0 := by
    rw [hPol, ← RingHom.map_det]
    exact aeval_of_ne_zero (p := p) hγ hPol0
  have hy0 : ∀ b, y b = 0 := by
    have h3 : P.det • y = 0 := by
      rw [← Matrix.one_mulVec y, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, hPy,
        Matrix.mulVec_zero]
    intro b
    have := congrFun h3 b
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hdet
  show ev l ∈ V
  rw [← Submodule.Quotient.mk_eq_zero]
  have hcl : c l = 0 := by
    funext b
    have h1 := hy l b
    rw [hy0 b] at h1
    have h2 : integral (0 : Iwasawa O G) l = 0 := (Kernel.int (p := p) O l).map_zero
    rw [h2, map_zero] at h1
    exact ((mul_eq_zero.1 h1.symm).resolve_left ek)
  apply bQ.repr.injective
  rw [map_zero]
  ext b
  exact congrFun hcl b

end Cancel

variable (Z : ZetaOperators h F O) (ℋ : Set (Matrix (Fin h) (Fin h) k))

def HeckeLetterSpan (T : F.Lev) : Submodule k (Matrix (Fin h) (Fin h) k) :=
  Submodule.span k {x | ∃ H ∈ Algebra.adjoin k ℋ, ∃ l : LocallyConstant (ClassGroupModTorsion T) ℤ, x = H * Z.at_ (algebraMap O k) l}

omit [CA.IsCNL O] [PComplete p O] [IsDomain O] [IsFractionRing O k] in
theorem mul_mem_heckeSpan {T : F.Lev} {a : Matrix (Fin h) (Fin h) k} (ha : a ∈ Algebra.adjoin k ℋ) {x : Matrix (Fin h) (Fin h) k}
    (hx : x ∈ HeckeLetterSpan Z ℋ T) : a * x ∈ HeckeLetterSpan Z ℋ T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, l, rfl⟩ := hx
    exact Submodule.subset_span ⟨a * H, mul_mem ha hH, l, (mul_assoc _ _ _).symm⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

omit [CA.IsCNL O] [PComplete p O] [IsDomain O] [IsFractionRing O k] in
theorem letter_mem_heckeSpan {T : F.Lev} (l : LocallyConstant (ClassGroupModTorsion T) ℤ) : Z.at_ (algebraMap O k) l ∈ HeckeLetterSpan Z ℋ T :=
  Submodule.subset_span ⟨1, one_mem _, l, (one_mul _).symm⟩

def Euler : Prop :=
  ∀ T, IsDeepModulus S T → ∀ w ∉ T, IsDeepModulus S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧
    ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (n + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
      Z.at_ (algebraMap O k) l = ∑ i, (a i).1 * Z.at_ (algebraMap O k) (l' i)

omit [CA.IsCNL O] in
theorem step (hE : Euler (S := S) Z ℋ) {T : F.Lev} (hT : IsDeepModulus S T) {w : Place p} (hw : w ∉ T) (hTw : IsDeepModulus S (T.add w)) :
    HeckeLetterSpan Z ℋ T ≤ HeckeLetterSpan Z ℋ (T.add w) := by
  classical
  obtain ⟨r, -, cr, -⟩ := exists_coords (p := p) T
  have : IsMulTorsionFree (ClassGroupModTorsion T) :=
    Function.Injective.isMulTorsionFree (cr.toMulEquiv : ClassGroupModTorsion T →* Multiplicative (Fin r → ℤ_[p])) cr.injective
  have : IsDomain (Iwasawa O (ClassGroupModTorsion T)) := Iwasawa.instIsDomain (p := p)
  obtain ⟨φ0, hφ0⟩ := Place.exists_isFrob F.K w
  let φ : F.G := ⟨φ0, hφ0.1⟩
  have fr : w.IsFrob F.G φ := hφ0
  obtain ⟨n, a, a0, hrel⟩ := hE T hT w hw hTw φ fr
  have leT : T ≤ T.add w := fun x hx => Or.inl hx
  obtain ⟨π, hπ⟩ := exists_lower leT
  have hγ : toG T φ ≠ 1 := by
    have hSw : w ∉ S := fun m => hw (hT.le m)
    have hwTw : w ∈ T.add w := Or.inr ⟨1, one_mem _, one_smul _ _⟩
    have h1 := hTw.inf w hwTw hSw φ fr
    obtain ⟨πS, hπS⟩ := exists_lower hT.le
    intro z
    apply h1
    rw [← hπS, z, map_one]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨H, hH, l, rfl⟩
  refine mul_mem_heckeSpan Z ℋ hH ?_
  refine cancel (p := p) (toG T φ) hγ (HeckeLetterSpan Z ℋ (T.add w)) (fun i => (a i).1)
    (fun i x hx => mul_mem_heckeSpan Z ℋ (Algebra.subset_adjoin (a i).2) hx) a0 (Z T) ?_ l
  intro l₀
  have := hrel (l₀.comap ⟨π, π.continuous⟩) (fun i => Integral.shift l₀ (toG T φ ^ i.1)) (by
    intro i g
    show l₀ (toG T φ ^ i.1 * toG T g) = l₀ (π (toG (T.add w) (g * φ ^ i.1)))
    rw [hπ, map_mul (toG T), map_pow (toG T), mul_comm])
  have h2 := letter_mem_heckeSpan Z ℋ (T := T.add w) (l₀.comap ⟨π, π.continuous⟩)
  rw [this] at h2
  exact h2

omit [CA.IsCNL O] in
theorem chain (hE : Euler (S := S) Z ℋ) {T' : F.Lev} (hT' : IsDeepModulus S T') :
    ∀ (N : ℕ) (T₀ : F.Lev), (T'.primes \ T₀.primes).card = N → IsDeepModulus S T₀ → T₀ ≤ T' → HeckeLetterSpan Z ℋ T₀ ≤ HeckeLetterSpan Z ℋ T' := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T₀ hN h0 le
  have stab : ∀ {T : F.Lev} {g : 𝔾 p}, g ∈ F.G → ∀ {x : Place p}, x ∈ T → g • x ∈ T :=
    fun {T} {g} hg {x} hx => T.isLevel.stable g hg x hx
  by_cases hne : (T'.primes \ T₀.primes).Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨hv1, hv0⟩ := Finset.mem_sdiff.1 hv
    have hw' : v.place ∈ T' := (Fld.Lev.mem_primes T').1 hv1
    have hw0 : v.place ∉ T₀ := fun m => hv0 ((Fld.Lev.mem_primes T₀).2 m)
    have le1 : T₀ ≤ T₀.add v.place := fun x hx => Or.inl hx
    have le2 : T₀.add v.place ≤ T' := by
      rintro x (hx | ⟨g, hg, rfl⟩)
      · exact le hx
      · exact stab hg hw'
    have h1 : IsDeepModulus S (T₀.add v.place) :=
      ⟨⟨h0.le.trans le1, fun x hx hxS => hT'.deep x (le2 hx) hxS⟩, fun x hx hxS φ fr => hT'.inf x (le2 hx) hxS φ fr⟩
    have sub : T'.primes \ (T₀.add v.place).primes ⊆ T'.primes \ T₀.primes := by
      intro u hu
      obtain ⟨hu1, hu0⟩ := Finset.mem_sdiff.1 hu
      exact Finset.mem_sdiff.2 ⟨hu1, fun m => hu0 ((Fld.Lev.mem_primes _).2 (le1 ((Fld.Lev.mem_primes _).1 m)))⟩
    have lt : (T'.primes \ (T₀.add v.place).primes).card < N := by
      rw [← hN]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨v, hv, fun m => ?_⟩)
      exact (Finset.mem_sdiff.1 m).2 ((Fld.Lev.mem_primes _).2 (Or.inr ⟨1, one_mem _, one_smul _ _⟩))
    exact (step Z ℋ hE h0 hw0 h1).trans (ih _ lt _ rfl h1 le2)
  · have sub : T'.primes ⊆ T₀.primes := by
      intro v hv
      by_contra hv0
      exact hne ⟨v, Finset.mem_sdiff.2 ⟨hv, hv0⟩⟩
    have le' : T' ≤ T₀ := by
      intro x hx
      have h1 : (F.prime x).place ∈ T' := by rw [← Fld.mover_smul]; exact stab (Fld.mover_mem F x) hx
      have h2 : (F.prime x).place ∈ T₀ := (Fld.Lev.mem_primes T₀).1 (sub ((Fld.Lev.mem_primes T').2 h1))
      rw [← Fld.mover_smul] at h2
      have h3 := stab (inv_mem (Fld.mover_mem F x)) h2
      rwa [inv_smul_smul] at h3
    rw [le_antisymm le le']

end HeckeSpanOfLetters

open HeckeSpanOfLetters in
theorem span_letters {Z : ZetaOperators h F O} {ℋ : Set (Matrix (Fin h) (Fin h) k)}
    (hℋ : (∀ a ∈ ℋ, (∀ b ∈ ℋ, Commute a b) ∧ ∀ ν : Name S, Commute a (Z.at_ (algebraMap O k) ν.l)) ∧
      ∀ T, IsDeepModulus S T → ∀ w ∉ T, IsDeepModulus S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (n + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Z.at_ (algebraMap O k) l = ∑ i, (a i).1 * Z.at_ (algebraMap O k) (l' i))
    {T' : F.Lev} (hT' : IsDeepModulus S T') (ν : Name S) (le : ν.T ≤ T') :
    ∃ (m : ℕ) (H : Fin m → Matrix (Fin h) (Fin h) k) (L : Fin m → LocallyConstant (ClassGroupModTorsion T') ℤ),
      (∀ i, H i ∈ Algebra.adjoin k ℋ) ∧ Z.at_ (algebraMap O k) ν.l = ∑ i, H i * Z.at_ (algebraMap O k) (L i) := by
  have hmem : Z.at_ (algebraMap O k) ν.l ∈ HeckeLetterSpan Z ℋ T' :=
    chain Z ℋ hℋ.2 hT' _ ν.T rfl ν.mdl le (letter_mem_heckeSpan Z ℋ ν.l)
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.1 hmem
  choose H hH L hL using fun i => (g i).2
  refine ⟨m, fun i => c i • H i, L, fun i => Subalgebra.smul_mem _ (hH i) (c i), ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL i, smul_mul_assoc]

end ArtinAllFieldsProofs.NoPoleAtZeros
