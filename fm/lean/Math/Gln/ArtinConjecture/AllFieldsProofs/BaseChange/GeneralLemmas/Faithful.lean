import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Derivative
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Regular
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {N : ℕ}
  {𝔰 : Ideal (S.𝔸 O N)}

theorem hom_out {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (a b : S.LevelClassGroup) : η (S.out (a * b)) = η (S.out a) + η (S.out b) := by
  obtain ⟨c, hc⟩ := Lev.isFn_of_mem h
  have e : η (S.out (a * b)) = η (S.out a * S.out b) := by
    rw [hc, Function.comp_apply, Function.comp_apply, map_mul S.toCl, S.toCl_out, S.toCl_out, S.toCl_out]
  rw [e, h.1]

theorem exists_vectors {κ M ι : Type} [Field κ] [Fintype ι] [DecidableEq ι] (L : ι → M → κ)
    (h : ∀ a : ι → κ, (∀ η, ∑ t, a t * L t η = 0) → a = 0) :
    ∃ v : ι → M, ∀ s₀, ∃ c : ι → κ, ∀ s, ∑ t, c t * L t (v s) = if s₀ = s then 1 else 0 := by
  let w : M → ι → κ := fun η t => L t η
  have top : Submodule.span κ (Set.range w) = ⊤ := by
    by_contra ne
    obtain ⟨f, f0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    have key : ∀ u : ι → κ, f u = ∑ t, f (Pi.single t 1) * u t := fun u => by
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [map_sum, mul_comm]
    have a0 := h (fun t => f (Pi.single t 1)) fun η => by
      rw [← key (w η)]; exact le (Submodule.subset_span ⟨η, rfl⟩)
    exact f0 (LinearMap.ext fun u => by rw [key]; simp [congrFun a0])
  obtain ⟨b, hb, sp, li⟩ := exists_linearIndependent κ (Set.range w)
  let B := Module.Basis.mk li (by rw [Subtype.range_coe, sp, top])
  let e := (Pi.basisFun κ ι).indexEquiv B
  choose v hv using fun s => hb (e s).2
  refine ⟨v, fun s₀ => ?_⟩
  let A : Matrix ι ι κ := Matrix.of fun s t => L t (v s)
  have hA : IsUnit A := by
    refine Matrix.linearIndependent_rows_iff_isUnit.1 ?_
    have : A.row = (fun x : b => (x : ι → κ)) ∘ e := funext hv
    rw [this]; exact li.comp _ e.injective
  refine ⟨fun t => A⁻¹ t s₀, fun s => ?_⟩
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).1 hA)) s) s₀
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [eq_comm (a := s₀), ← this]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem root_one (h𝔰 : 𝔰.IsPrime) (hp : (p : S.𝔸 O N) ∈ 𝔰) {a : S.Tor N} {m : ℕ} (hm : m ≠ 0) (h : Lev.Sd.ch 𝔰 a ^ m = 1) :
    Lev.Sd.ch 𝔰 a = 1 := by
  obtain ⟨b, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  have : CharP (S.𝔸 O N ⧸ 𝔰) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔰)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp)
  let r : S.𝔸 O N ⧸ 𝔰 := Lev.Sd.ch 𝔰 a
  have h1 : r ^ m' = 1 := by
    have h2 : (r ^ m') ^ p ^ b = 1 := by
      rw [← pow_mul, mul_comm m']; exact congrArg Units.val h
    have h3 : (r ^ m' - 1) ^ p ^ b = 0 := by rw [sub_pow_char_pow, one_pow, h2, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h3)
  have h4 : (∑ i ∈ Finset.range m', r ^ i) * (r - 1) = 0 := by rw [geom_sum_mul, h1, sub_self]
  have u : IsUnit (∑ i ∈ Finset.range m', r ^ i) := by
    have e : ∑ i ∈ Finset.range m', r ^ i = Ideal.Quotient.mk 𝔰 (∑ i ∈ Finset.range m', of O a ^ i) := by
      simp only [map_sum, map_pow]; rfl
    rw [e]
    refine IsUnit.map _ (IsLocalRing.notMem_maximalIdeal.1 fun hmem => ?_)
    rw [maximalIdeal_eq, mem_adicIdeal] at hmem
    simp only [map_sum, map_pow, aug_of, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hmem
    have hc : Nat.Coprime m' p := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm').symm
    obtain ⟨c, d, e⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (m' : ℤ) (p : ℤ) = 1 from hc)
    have := congrArg (Int.cast : ℤ → O) e
    push_cast at this
    exact (maximalIdeal.isMaximal O).isPrime.one_notMem (this ▸ add_mem (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ (PComplete.mem_maximalIdeal p O)))
  exact Units.ext (sub_eq_zero.1 (u.mul_right_eq_zero.1 h4))

theorem edge_zero {κ : Type} [Field κ] [PComplete p κ] {𝔭 : Ideal S.Λ} (link : S.IsLink 𝔭) (x : Pt ℤ_[p] S.LevelClassGroup κ) (x0 : ∀ μ, x μ = 0 ↔ μ ∈ 𝔭)
    (G : F.G) {a b c : κ}
    (key : ∀ ψ ∈ S.homs ℤ_[p], a * x (S.zetaMul ψ) + b * x (S.zetaMul (F.dε * ψ)) - c * padicIntHom p κ (ψ G) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨η₁, m₁, η₂, m₂, hdet⟩ := link.exists_minor
  let A := fun ψ => x (S.zetaMul ψ)
  let B := fun ψ => x (S.zetaMul (F.dε * ψ))
  let D' := S.zetaMul η₁ * S.zetaMul (F.dε * η₂) - S.zetaMul η₂ * S.zetaMul (F.dε * η₁)
  have hD' : x D' ≠ 0 := fun e0 => hdet ((x0 _).1 e0)
  have k1 := key η₁ m₁
  have k2 := key η₂ m₂
  let a' := algebraMap ℤ_[p] S.Λ (η₁ G) * S.zetaMul (F.dε * η₂) - algebraMap ℤ_[p] S.Λ (η₂ G) * S.zetaMul (F.dε * η₁)
  let b' := algebraMap ℤ_[p] S.Λ (η₂ G) * S.zetaMul η₁ - algebraMap ℤ_[p] S.Λ (η₁ G) * S.zetaMul η₂
  have xc : ∀ z : ℤ_[p], x (algebraMap ℤ_[p] S.Λ z) = padicIntHom p κ z := fun z => RingHom.congr_fun (padicIntHom_unique (x.comp (algebraMap ℤ_[p] S.Λ))) z
  have ea : a * x D' = c * x a' := by
    simp only [D', a', map_sub, map_mul, xc]; linear_combination (B η₂) * k1 - (B η₁) * k2
  have eb : b * x D' = c * x b' := by
    simp only [D', b', map_sub, map_mul, xc]; linear_combination (A η₁) * k2 - (A η₂) * k1
  by_cases c0 : c = 0
  · rw [c0, zero_mul] at ea eb
    exact ⟨(mul_eq_zero.1 ea).resolve_right hD', (mul_eq_zero.1 eb).resolve_right hD'⟩
  obtain ⟨ha', hb'⟩ := link.smooth a' b' (-D') G fun ψ hψ => (x0 _).1 (by
    refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left c0
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_neg, xc]
    linear_combination (x D') * key ψ hψ - (A ψ) * ea - (B ψ) * eb)
  rw [(x0 a').2 ha', mul_zero] at ea
  rw [(x0 b').2 hb', mul_zero] at eb
  exact ⟨(mul_eq_zero.1 ea).resolve_right hD', (mul_eq_zero.1 eb).resolve_right hD'⟩

set_option maxHeartbeats 1600000 in
theorem general_faithful (hS : S.HasSplitArtinAndInjectiveUnits) (h : Minimal S.IsSeedPt 𝔰) {g : Fin N → S.LevelClassGroup} (hg : of O (∏ i, S.glob i (g i)) - 1 ∈ 𝔰) (i) :
    IsOfFinOrder (g i) := by
  classical
  by_contra hi
  obtain ⟨d, eq, eq1⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
  let T := CommGroup.torsion S.LevelClassGroup
  let v : Fin N → Fin d → ℤ_[p] := fun k => Multiplicative.toAdd (eq (g k)).2
  have vi : v i ≠ 0 := fun e => hi (by
    have e' : eq (g i) = ((eq (g i)).1, 1) := Prod.ext rfl (Multiplicative.toAdd.injective e)
    have e'' := (congrArg eq.symm e').trans (eq1 _)
    rw [ContinuousMulEquiv.symm_apply_apply] at e''
    rw [e'']; exact (eq (g i)).1.2)
  let n := ∏ k, orderOf (eq (g k)).1
  have tor : ∀ k, IsOfFinOrder (eq (g k)).1 := fun k => Submonoid.isOfFinOrder_coe.1 (eq (g k)).1.2
  have n0 : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (tor k).orderOf_pos.ne'
  have npow : ∀ k, (eq (g k)).1 ^ n = 1 := fun k => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
  obtain ⟨l, hl⟩ := Function.ne_iff.1 vi
  obtain ⟨q, -, hq⟩ := (Finset.univ : Finset (Fin N × Fin d)).exists_max_image (fun q => ‖v q.1 q.2‖) ⟨(i, l), Finset.mem_univ _⟩
  have q0 : v q.1 q.2 ≠ 0 := fun e => hl (norm_le_zero_iff.1 ((hq (i, l) (Finset.mem_univ _)).trans_eq (by rw [e, norm_zero])))
  let a := (v q.1 q.2).valuation
  have dvd : ∀ k m, ∃ w, v k m = (p : ℤ_[p]) ^ a * w := fun k m => by
    have := hq (k, m) (Finset.mem_univ _)
    rw [PadicInt.norm_eq_zpow_neg_valuation q0] at this
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ a).1 this)
  choose w hw using dvd
  have wu : IsUnit (w q.1 q.2) := by
    have : w q.1 q.2 = (PadicInt.unitCoeff q0 : ℤ_[p]) := mul_left_injective₀ (pow_ne_zero a (NeZero.ne (p : ℤ_[p]))) ((mul_comm _ _).trans ((hw q.1 q.2).symm.trans (PadicInt.unitCoeff_spec q0)))
    rw [this]; exact Units.isUnit _
  let hh : Fin N → S.LevelClassGroup := fun k => eq.symm (1, Multiplicative.ofAdd (w k))
  have hpow : ∀ k, g k ^ n = hh k ^ (n * p ^ a) := fun k => eq.injective (by
    rw [map_pow, map_pow, ContinuousMulEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · show (eq (g k)).1 ^ n = _
      rw [npow]; simp
    · show (eq (g k)).2 ^ _ = Multiplicative.ofAdd (w k) ^ _
      rw [pow_mul', ← show (eq (g k)).2 = Multiplicative.ofAdd (w k) ^ p ^ a from Multiplicative.toAdd.injective (funext fun m => by
        rw [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]; exact hw k m)])
  have := h.prop.prime
  have hp : (p : S.𝔸 O N) ∈ 𝔰 := h.prop.eis_le Lev.p_mem_eis
  have hH : Lev.Sd.ch 𝔰 (∏ k, S.glob k (hh k)) = 1 := by
    refine root_one h.prop.prime hp (m := n * p ^ a) (mul_ne_zero n0 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) ?_
    rw [← map_pow, ← Finset.prod_pow]
    simp only [← map_pow, ← hpow]
    simp only [map_pow, Finset.prod_pow]
    rw [Lev.Sd.character_eq_one_iff_sub_one_mem.2 hg, one_pow]
  let κ := FractionRing (S.𝔸 O N ⧸ 𝔰)
  let x : Pt O (S.Tor N) κ := (algebraMap (S.𝔸 O N ⧸ 𝔰) κ).comp (Ideal.Quotient.mk 𝔰)
  have x0 : ∀ μ, x μ = 0 ↔ μ ∈ 𝔰 := fun μ => (map_eq_zero_iff (algebraMap (S.𝔸 O N ⧸ 𝔰) κ) (IsFractionRing.injective (S.𝔸 O N ⧸ 𝔰) κ)).trans Ideal.Quotient.eq_zero_iff_mem
  have pκ : (p : κ) = 0 := by rw [← map_natCast x]; exact (x0 _).2 hp
  have : PComplete p κ := PComplete.of_isNilpotent (pκ ▸ IsNilpotent.zero)
  let Edge := {e : Fin N × Fin N // e.1 < e.2 ∧ S.zeta ∈ S.ratios 𝔰 e.1 e.2}
  let xe : Edge → Pt ℤ_[p] S.LevelClassGroup κ := fun e => (x.pull (S.glob e.1.1 / S.glob e.1.2)).zp
  have xe0 : ∀ e μ, xe e μ = 0 ↔ μ ∈ S.ratios 𝔰 e.1.1 e.1.2 := fun e μ => (x0 _).trans Lev.Sd.mem_ratios.symm
  have uniq : ∀ k k' m : Fin N, k < m → k' < m → S.zeta ∈ S.ratios 𝔰 k m → S.zeta ∈ S.ratios 𝔰 k' m → k = k' := fun k k' m kl kl' kz kz' => by
    obtain ⟨c, -, -, uc⟩ := h.prop.seed m (Nat.zero_lt_of_lt kl)
    exact (uc k kl kz).trans (uc k' kl' kz').symm
  have link : ∀ e : Edge, S.IsLink (S.ratios 𝔰 e.1.1 e.1.2) := fun e => by
    obtain ⟨c, -, lc, uc⟩ := h.prop.seed e.1.2 (Nat.zero_lt_of_lt e.2.1)
    rwa [uc e.1.1 e.2.1 e.2.2]
  let hom := S.homs ℤ_[p]
  let M := Fin N → hom
  let diff : Edge → M → F.G → ℤ_[p] := fun e η => (η e.1.1 : F.G → ℤ_[p]) - (η e.1.2 : F.G → ℤ_[p])
  have diff_mem : ∀ e η, diff e η ∈ S.homs ℤ_[p] := fun e η => sub_mem (η e.1.1).2 (η e.1.2).2
  let val : M → ℤ_[p] := fun η => ∑ k, (η k : F.G → ℤ_[p]) (S.out (hh k))
  let L : (Edge ⊕ Edge) ⊕ Unit → M → κ := fun t η => Sum.elim
    (Sum.elim (fun e => xe e (S.zetaMul (diff e η))) (fun e => xe e (S.zetaMul (F.dε * diff e η))))
    (fun _ => padicIntHom p κ (val η)) t
  have zneg : ∀ (e : Edge) (f : F.G → ℤ_[p]), S.IsFn f → xe e (S.zetaMul (-f)) = -xe e (S.zetaMul f) := fun e f hf => by
    rw [← neg_one_smul ℤ_[p] f, show S.zetaMul ((-1 : ℤ_[p]) • f) = padicIntHom p S.Λ (-1) * S.zetaMul f from hf.int_smul _ _, map_neg, map_one, map_mul, map_neg, map_one, neg_one_mul]
  have zzero : ∀ (e : Edge), xe e (S.zetaMul 0) = 0 := fun e => by
    rw [show S.zetaMul 0 = padicIntHom p S.Λ 0 * S.zetaMul 1 from (congrArg S.zetaMul (zero_smul ℤ_[p] (1 : F.G → ℤ_[p])).symm).trans (Lev.isFn_one.int_smul _ _), map_zero, zero_mul, map_zero]
  have indep : ∀ a : (Edge ⊕ Edge) ⊕ Unit → κ, (∀ η, ∑ t, a t * L t η = 0) → a = 0 := fun a ha => by
    have edge : ∀ e : Edge, a (.inl (.inl e)) = 0 ∧ a (.inl (.inr e)) = 0 := fun e => by
      let E' : Fin N → Fin N → Prop := fun a b => a < b ∧ S.zeta ∈ S.ratios 𝔰 a b
      let D : Finset (Fin N) := Finset.univ.filter (Relation.ReflTransGen E' e.1.2)
      have memD : ∀ l, l ∈ D ↔ Relation.ReflTransGen E' e.1.2 l := fun l => by simp [D]
      have Dge : ∀ l ∈ D, e.1.2 ≤ l := fun l hl => by
        induction (memD l).1 hl with
        | refl => exact le_rfl
        | tail _ e' ih => exact (ih ((memD _).2 (by assumption))).trans e'.1.le
      have iD : e.1.1 ∉ D := fun hi => (Dge _ hi).not_gt e.2.1
      have jD : e.1.2 ∈ D := (memD _).2 .refl
      have Diff : ∀ f : Edge, f ≠ e → (f.1.1 ∈ D ↔ f.1.2 ∈ D) := fun f ne => by
        refine ⟨fun hk => (memD _).2 (((memD _).1 hk).tail f.2), fun hl => ?_⟩
        rcases Relation.ReflTransGen.cases_tail ((memD _).1 hl) with e0 | ⟨c, hc, ec⟩
        · exact (ne (Subtype.ext (Prod.ext (uniq _ _ _ f.2.1 (e0 ▸ e.2.1) f.2.2 (e0 ▸ e.2.2)) e0))).elim
        · rw [uniq _ c _ f.2.1 ec.1 f.2.2 ec.2]; exact (memD _).2 hc
      let H := ∏ k ∈ D, hh k
      have key : ∀ ψ ∈ S.homs ℤ_[p],
          a (.inl (.inl e)) * xe e (S.zetaMul ψ) + a (.inl (.inr e)) * xe e (S.zetaMul (F.dε * ψ)) - a (.inr ()) * padicIntHom p κ (ψ (S.out H)) = 0 := fun ψ hψ => by
        let η : M := fun k => if k ∈ D then ⟨ψ, hψ⟩ else 0
        have de : diff e η = -ψ := by simp [diff, η, iD, jD]
        have dne : ∀ f, f ≠ e → diff f η = 0 := fun f ne => by
          have := Diff f ne
          by_cases hk : f.1.1 ∈ D <;> simp_all [diff, η]
        have vH : val η = ψ (S.out H) := by
          have hs : ∀ s : Finset (Fin N), ψ (S.out (∏ k ∈ s, hh k)) = ∑ k ∈ s, ψ (S.out (hh k)) := fun s => by
            induction s using Finset.induction_on with
            | empty => simpa using hom_out hψ 1 1
            | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, hom_out hψ, ih]
          rw [hs]
          show (∑ k, (η k : F.G → ℤ_[p]) (S.out (hh k))) = _
          rw [← Finset.sum_subset (Finset.subset_univ D) (fun k _ hk => by simp [η, hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [η, hk]
        have := ha η
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_eq_single e, Fintype.sum_eq_single e, Fintype.sum_unique] at this
        · simp only [L, Sum.elim_inl, Sum.elim_inr, de, mul_neg, zneg e ψ (Lev.isFn_of_mem hψ), zneg e _ (Lev.isFn_dε.mul (Lev.isFn_of_mem hψ)), vH] at this
          linear_combination -this
        · intro f ne; simp [L, dne f ne, zzero]
        · intro f ne; simp [L, dne f ne, zzero]
      exact edge_zero (link e) (xe e) (xe0 e) (S.out H) key
    have last : a (.inr ()) = 0 := by
      let c := fun z : S.LevelClassGroup => Multiplicative.toAdd (eq z).2 q.2
      have hc : (c ∘ S.toCl) ∈ S.homs ℤ_[p] := ⟨fun g h => by simp [c, map_mul], fun g hg => by
        simp [c, show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 hg]⟩
      let η : M := fun k => if k = q.1 then ⟨_, hc⟩ else 0
      have hv : val η = w q.1 q.2 := by
        show (∑ k, _) = _
        rw [Finset.sum_eq_single q.1 (fun k _ hk => by simp [η, hk]) (by simp)]
        simp [η, c, hh]
      have := ha η
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_zero (fun e _ => by rw [(edge e).1, zero_mul]),
        Finset.sum_eq_zero (fun e _ => by rw [(edge e).2, zero_mul]), zero_add, zero_add, Fintype.sum_unique] at this
      refine (mul_eq_zero.1 this).resolve_right ?_
      show padicIntHom p κ (val η) ≠ 0
      rw [hv]; exact (wu.map _).ne_zero
    funext t
    rcases t with (e | e) | _
    exacts [(edge e).1, (edge e).2, last]
  obtain ⟨vec, inv⟩ := exists_vectors L indep
  let ι := (Edge ⊕ Edge) ⊕ Unit
  let Z := Multiplicative (ι → ℤ_[p])
  let η : ι → Fin N → F.G → ℤ_[p] := fun s k => (vec s k).1
  let φ : S.Tor N →ₜ* Z :=
    ⟨{ toFun := fun t => Multiplicative.ofAdd fun s => ∑ k, η s k (S.out (S.art (t k)))
       map_one' := by
         refine congrArg Multiplicative.ofAdd (funext fun s => Finset.sum_eq_zero fun k _ => ?_)
         have := hom_out (vec s k).2 1 1
         simp only [mul_one, left_eq_add] at this
         rw [Pi.one_apply, map_one]; exact this
       map_mul' := fun t t' => by
         rw [← ofAdd_add]; refine congrArg Multiplicative.ofAdd (funext fun s => ?_)
         rw [Pi.add_apply, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun k _ => by rw [Pi.mul_apply, map_mul]; exact hom_out (vec s k).2 _ _ },
      continuous_ofAdd.comp (continuous_pi fun s => continuous_finset_sum _ fun k _ =>
        (Lev.isFn_of_mem (vec s k).2).continuous.comp (S.art.continuous.comp (continuous_apply k)))⟩
  let Φ : S.𝔸 O N →+* Iwasawa κ Z := (push κ φ).toRingHom.comp x.taylor
  have augΦ : ∀ μ, aug κ Z (Φ μ) = x μ := fun μ => by
    show aug κ Z (push κ φ (x.taylor μ)) = _
    rw [aug_push, Pt.aug_taylor]
  let H₀ := ∏ k, S.glob k (hh k)
  let y : ι → Iwasawa κ Z := Sum.elim
    (Sum.elim (fun e => Φ (push O (S.glob e.1.1 / S.glob e.1.2) (mapCoeff _ (padicIntHom p O) S.zeta)))
      (fun e => Φ (push O (S.glob e.1.1 / S.glob e.1.2) (mapCoeff _ (padicIntHom p O) S.zeta'))))
    (fun _ => Φ (of O H₀ - 1))
  have h0 : x (of O H₀) = 1 := by
    have := (x0 _).2 (Lev.Sd.character_eq_one_iff_sub_one_mem.1 hH)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have y0 : ∀ t, aug κ Z (y t) = 0 := by
    rintro ((e | e) | _) <;> show aug κ Z (Φ _) = 0 <;> rw [augΦ]
    · exact (xe0 e _).2 e.2.2
    · exact (xe0 e _).2 (link e).zeta'_mem
    · exact (x0 _).2 (Lev.Sd.character_eq_one_iff_sub_one_mem.1 hH)
  have art_glob : ∀ k c m, S.art (S.glob k c m) = if m = k then c else 1 := fun k c m => by
    show S.art (Pi.mulSingle (M := fun _ : Fin N => S.H) k (S.sec c) m) = _
    by_cases e : m = k
    · subst e; rw [Pi.mulSingle_eq_same, if_pos rfl, hS.artin_section]
    · rw [Pi.mulSingle_eq_of_ne e, if_neg e, map_one]
  have out1 : ∀ s k, η s k (S.out 1) = 0 := fun s k => by
    have := hom_out (vec s k).2 1 1
    simpa using this
  have momE : ∀ (e : Edge) μ s, measureIntegral (Φ (push O (S.glob e.1.1 / S.glob e.1.2) (mapCoeff _ (padicIntHom p O) μ))) (coord s) = S.int ((xe e).taylor μ) (diff e (vec s)) := fun e μ s => by
    show measureIntegral (push κ φ (x.taylor _)) _ = _
    rw [← Pt.pull_apply, Pt.taylor_pull]
    show measureIntegral (push κ φ (push κ _ ((x.pull _).taylor _))) _ = _
    rw [Pt.taylor_mapCoeff, moment_push (continuous_coord s), moment_push ((continuous_coord s).comp (map_continuous φ))]
    refine congrArg _ (funext fun c => ?_)
    show ∑ k, η s k (S.out (S.art ((S.glob e.1.1 / S.glob e.1.2) c k))) = (vec s e.1.1).1 (S.out c) - (vec s e.1.2).1 (S.out c)
    have split : ∀ k, η s k (S.out (S.art ((S.glob e.1.1 / S.glob e.1.2) c k))) = (if k = e.1.1 then η s k (S.out c) else 0) - (if k = e.1.2 then η s k (S.out c) else 0) := fun k => by
      have hd : S.art ((S.glob e.1.1 / S.glob e.1.2) c k) = (if k = e.1.1 then c else 1) / (if k = e.1.2 then c else 1) := by
        rw [Lev.Sd.glob_div, ← art_glob e.1.1, ← art_glob e.1.2, ← map_div]; rfl
      have sub : ∀ a b : S.LevelClassGroup, η s k (S.out (a / b)) = η s k (S.out a) - η s k (S.out b) := fun a b => by
        rw [eq_sub_iff_add_eq, ← hom_out (vec s k).2, div_mul_cancel]
      rw [hd, sub]
      split_ifs <;> simp [out1]
    rw [Finset.sum_congr rfl fun k _ => split k, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  have lin : ∀ t s, measureIntegral (y t) (coord s) = L t (vec s) := by
    rintro ((e | e) | _) s
    · exact (momE e _ s).trans (Lev.apply_zetaMul (Lev.isFn_of_mem (diff_mem e _)) _).symm
    · exact (momE e _ s).trans (apply_zetaMul_dε _ (diff_mem e _)).symm
    · show measureIntegral (Φ (of O H₀ - 1)) _ = padicIntHom p κ (val (vec s))
      have e1 : Φ (of O H₀) = of κ (φ H₀) := by
        show push κ φ (x.taylor _) = _
        rw [Pt.taylor_of, map_mul, Pt.coe_chr, h0, map_one, map_one, one_mul, push_of]
      have k := moment_add_left (Φ (of O H₀ - 1)) 1 (continuous_coord (p := p) s)
      rw [← map_one Φ, ← map_add, sub_add_cancel, map_one, e1, measureIntegral_of (continuous_coord s), ← map_one (of κ (G := Z)), measureIntegral_of (continuous_coord s),
        show coord s (1 : Z) = 0 from rfl, map_zero, add_zero] at k
      rw [← k]
      refine congrArg _ (show (∑ k, η s k (S.out (S.art (H₀ k)))) = ∑ k, (vec s k).1 (S.out (hh k)) from Finset.sum_congr rfl fun k _ => ?_)
      have ek : S.art ((∏ m, S.glob m (hh m)) k) = hh k := by
        rw [Finset.prod_apply, map_prod]
        simp only [art_glob]
        rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ _)]
      show η s k (S.out (S.art ((∏ m, S.glob m (hh m)) k))) = (vec s k).1 (S.out (hh k))
      rw [ek]
  obtain ⟨Q, hQ, Qle, Qy, Qnot⟩ := exists_prime pκ y y0 (fun s₀ => by
    obtain ⟨c, hc⟩ := inv s₀; exact ⟨c, fun s => by simp only [lin]; exact hc s⟩) (.inr ())
  let 𝔱 := Q.comap Φ
  have : 𝔱.IsPrime := Ideal.comap_isPrime _ _
  have le : 𝔱 ≤ 𝔰 := fun μ hμ => by
    have := Qle hμ
    rw [maximalIdeal_eq, mem_adicIdeal, augΦ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at this
    exact (x0 μ).1 this
  have eis : S.eis O N ≤ 𝔱 := Lev.eis_le_iff.2 ⟨by rw [Ideal.mem_comap, map_natCast, ← map_natCast (algebraMap κ (Iwasawa κ Z)), pκ, map_zero]; exact zero_mem _, fun k u hu => by
    have hx : x (of O (S.emb k u)) = 1 := by
      have := (x0 _).2 ((Lev.eis_le_iff.1 h.prop.eis_le).2 k u hu)
      rwa [map_sub, map_one, sub_eq_zero] at this
    have hφ : φ (S.emb k u) = 1 := congrArg Multiplicative.ofAdd (funext fun s => Finset.sum_eq_zero fun m _ => by
      show η s m (S.out (S.art (Pi.mulSingle (M := fun _ : Fin N => S.H) k u m))) = 0
      by_cases e : m = k
      · subst e; rw [Pi.mulSingle_eq_same, S.mem_U.1 hu, out1]
      · rw [Pi.mulSingle_eq_of_ne e, map_one, out1])
    have e1 : Φ (of O (S.emb k u) - 1) = 0 := by
      show push κ φ (x.taylor _) = 0
      rw [map_sub, map_one, Pt.taylor_of, Pt.coe_chr, hx, map_one, one_mul, map_sub, push_of, hφ, map_one, map_one, sub_self]
    rw [Ideal.mem_comap, e1]; exact zero_mem _⟩
  have seed : S.IsSeedPt 𝔱 := (h.prop.iff_of_le le).2 (sup_le eis (iSup_le fun k => iSup_le fun m => iSup_le fun km => iSup_le fun kz =>
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.insert_subset (Qy (.inl (.inl ⟨(k, m), km, kz⟩)) (by simp))
      (Set.singleton_subset_iff.2 (Qy (.inl (.inr ⟨(k, m), km, kz⟩)) (by simp)))))))
  exact Qnot (h.2 seed le (Lev.Sd.character_eq_one_iff_sub_one_mem.1 hH))

end ArtinAllFieldsProofs.RatioQuotientCollision
