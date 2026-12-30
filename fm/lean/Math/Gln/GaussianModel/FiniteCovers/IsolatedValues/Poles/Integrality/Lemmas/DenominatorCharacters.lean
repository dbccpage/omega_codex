import Mathlib

noncomputable section
namespace FiniteCoverTheory.Isolation
open Set Filter

def den (g : ℝ) : ℕ := sInf {d : ℕ | 0 < d ∧ IsIntegral ℤ (d * g)}

theorem Chars.isIntegral_int (m : ℤ) : IsIntegral ℤ (m : ℝ) := isIntegral_algebraMap

theorem den_dvd_iff {g : ℝ} {d : ℕ} : den g ∣ d ↔ IsIntegral ℤ (d * g) := by
  rcases d.eq_zero_or_pos with rfl | p
  · simpa using isIntegral_zero
  have nat (m : ℕ) : IsIntegral ℤ (m : ℝ) := Chars.isIntegral_int m
  constructor
  · rintro ⟨k, rfl⟩
    have i : IsIntegral ℤ (den g * g) := (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_mul_pos_right p))).2
    convert (nat k).mul i using 1
    push_cast; ring
  · intro h
    have i : 0 < den g ∧ IsIntegral ℤ (den g * g) := Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ IsIntegral ℤ (d * g)}) ⟨d, p, h⟩
    by_contra n
    refine (Nat.mod_lt d i.1).not_ge (Nat.sInf_le ⟨Nat.emod_pos_of_not_dvd n, ?_⟩)
    convert h.sub ((nat (d / den g)).mul i.2) using 1
    have : ((d % den g : ℕ) + den g * (d / den g : ℕ) : ℝ) = d := mod_cast Nat.mod_add_div ..
    linear_combination g * this

namespace Chars

theorem isIntegral_den (g : ℝ) : IsIntegral ℤ (den g * g) := den_dvd_iff.1 dvd_rfl

theorem den_pos_iff {g : ℝ} : 0 < den g ↔ IsAlgebraic ℚ g := by
  constructor
  · intro p
    have i : IsIntegral ℚ (den g * g) := (isIntegral_den g).tower_top
    simpa [Rat.smul_def, p.ne'] using (i.smul (den g : ℚ)⁻¹).isAlgebraic
  · intro a
    obtain ⟨m, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 a).exists_integral_multiple
    refine Nat.pos_of_dvd_of_pos (den_dvd_iff.2 ?_) (Int.natAbs_pos.2 z)
    rcases abs_choice (m : ℝ) with e | e
    · simpa [e] using i
    · simpa [e] using i.neg

def integers (K : IntermediateField ℚ ℝ) : Submodule ℤ ℝ := (integralClosure ℤ ℝ).toSubmodule ⊓ K.toSubalgebra.toSubmodule.restrictScalars ℤ

theorem mem_integers {K x} : x ∈ integers K ↔ IsIntegral ℤ x ∧ x ∈ K := Iff.rfl

instance (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] : Module.Finite ℤ (integers K) := by
  have : NumberField K := {}
  let f : integers K →+ NumberField.RingOfIntegers K :=
    { toFun x := ⟨⟨x, x.2.2⟩, (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 x.2.1⟩, map_zero' := rfl, map_add' _ _ := rfl }
  exact .of_injective f.toIntLinearMap fun x y e => Subtype.ext (congrArg (fun z : NumberField.RingOfIntegers K => ((z : K) : ℝ)) e)

theorem exists_linear {M : Submodule ℤ ℝ} (φ : M →+ ℝ) : ∃ χ : ℝ →ₗ[ℚ] ℝ, ∀ x : M, χ x = φ x := by
  obtain ⟨χ, h⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom M.subtype.toAddMonoidHom Subtype.val_injective φ
  exact ⟨χ.toRatLinearMap, DFunLike.congr_fun h⟩

def Kills (K : IntermediateField ℚ ℝ) (χ : ℝ →ₗ[ℚ] ℝ) : Prop := ∀ x ∈ integers K, ∃ m : ℤ, χ x = m

theorem Kills.extend {K L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L] {χ} (h : Kills K χ) (l : K ≤ L) :
    ∃ χ', Kills L χ' ∧ ∀ x ∈ integers K, χ' x = χ x := by
  let N := (integers K).comap (integers L).subtype
  have : Module.IsTorsionFree ℤ (integers L ⧸ N) := .of_smul_eq_zero fun m x e => or_iff_not_imp_left.2 fun z => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul] at e
    have k : m • (x : ℝ) ∈ K := ((Submodule.Quotient.mk_eq_zero N).1 e).2
    exact (Submodule.Quotient.mk_eq_zero N).2 (mem_integers.2 ⟨x.2.1, by simpa [z] using K.div_mem k (intCast_mem K m)⟩)
  obtain ⟨s, e⟩ := Module.projective_lifting_property N.mkQ .id N.mkQ_surjective
  let r : integers L →ₗ[ℤ] integers L := .id - s ∘ₗ N.mkQ
  obtain ⟨χ', k⟩ := exists_linear (χ.toAddMonoidHom.comp ((integers L).subtype ∘ₗ r).toAddMonoidHom)
  refine ⟨χ', fun x m => ?_, fun x m => ?_⟩
  · rw [k ⟨x, m⟩]
    refine h (r ⟨x, m⟩) ((Submodule.Quotient.mk_eq_zero N (x := r ⟨x, m⟩)).1 ?_)
    exact (map_sub N.mkQ _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun e _).symm)
  · rw [k ⟨x, m.1, l m.2⟩]
    have : Submodule.Quotient.mk (p := N) ⟨x, m.1, l m.2⟩ = 0 := (Submodule.Quotient.mk_eq_zero N).2 m
    simp [r, this]

theorem exists_kills {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {g : ℝ} (m : g ∈ K) (p : 0 < den g) :
    ∃ χ, Kills K χ ∧ ∃ k : ℤ, χ (den g * g) = 1 + den g * k := by
  let b := Module.Free.chooseBasis ℤ (integers K)
  let x : integers K := ⟨den g * g, isIntegral_den g, K.mul_mem (natCast_mem K _) m⟩
  have : Ideal.span (insert (den g : ℤ) (range (b.repr x))) = ⊤ := by
    obtain ⟨e, he⟩ : ∃ e : ℕ, Ideal.span (insert (den g : ℤ) (range (b.repr x))) = Ideal.span {(e : ℤ)} := ⟨_, (Int.ideal_span_absNorm_eq_self _).symm⟩
    have dvd (y) (h : y ∈ insert (den g : ℤ) (range (b.repr x))) : (e : ℤ) ∣ y := Ideal.mem_span_singleton.1 (he ▸ Ideal.subset_span h)
    obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.1 (dvd _ (.inl rfl))
    choose c hc using fun i => dvd _ (.inr ⟨i, rfl⟩)
    have q : x = (e : ℤ) • ∑ i, c i • b i := by simp only [Finset.smul_sum, smul_smul, ← hc, b.sum_repr]
    generalize ∑ i, c i • b i = y at q
    have q : (e * d : ℝ) * g = e * y := by simpa [x, hd] using congrArg Subtype.val q
    rw [hd] at p
    have e0 := Nat.pos_of_mul_pos_right p
    have d0 := Nat.pos_of_mul_pos_left p
    have q : (y : ℝ) = d * g := mul_left_cancel₀ (a := (e : ℝ)) (by positivity) (by linarith)
    have := Nat.le_of_dvd d0 (den_dvd_iff.2 (q ▸ y.2.1))
    simp [he, show e = 1 by nlinarith]
  obtain ⟨a, z, hz, e⟩ := Ideal.mem_span_insert.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  obtain ⟨χ, h⟩ := exists_linear ((Int.castAddHom ℝ).comp (∑ i, c i • b.coord i).toAddMonoidHom)
  refine ⟨χ, fun y m => ⟨_, h ⟨y, m⟩⟩, -a, (h x).trans ?_⟩
  rify at e
  simp
  linarith

theorem exists_form {g : ℝ} (p : 0 < den g) :
    ∃ χ : ℝ →ₗ[ℚ] ℝ, (∀ x, IsIntegral ℤ x → ∃ m : ℤ, χ x = m) ∧ ∃ k : ℤ, χ (den g * g) = 1 + den g * k := by
  obtain ⟨a, all⟩ := (Algebraic.countable ℚ ℝ).exists_eq_range ⟨0, isAlgebraic_zero⟩
  let K (n) := IntermediateField.adjoin ℚ (insert g (a '' Iio n))
  have fin (n) : FiniteDimensional ℚ (K n) := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ (rfl | ⟨i, -, rfl⟩)
    exacts [(den_pos_iff.1 p).isIntegral, IsAlgebraic.isIntegral (all.ge ⟨i, rfl⟩)]
  have mono : Monotone K := fun i j l => IntermediateField.adjoin.mono _ _ _ (by gcongr)
  have mem : g ∈ K 0 := IntermediateField.subset_adjoin _ _ (.inl rfl)
  obtain ⟨χ₀, start, k, e⟩ := exists_kills mem p
  choose! next kills same using fun n χ (h : Kills (K n) χ) => h.extend (mono n.le_succ)
  let χ (n : ℕ) : ℝ →ₗ[ℚ] ℝ := n.rec χ₀ next
  have kill (n) : Kills (K n) (χ n) := n.rec start fun n => kills n _
  let germ : (ℕ → ℝ) →ₗ[ℚ] Germ (atTop : Filter ℕ) ℝ := (Germ.coeAddHom _).toRatLinearMap
  obtain ⟨lim, inv⟩ := (germ ∘ₗ LinearMap.pi fun _ => .id).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ => Germ.const_inj.1)
  have key (n x) (m : x ∈ integers (K n)) : (lim ∘ₗ germ ∘ₗ LinearMap.pi χ) x = χ n x := by
    refine (congrArg lim (Germ.coe_eq.2 (eventually_atTop.2 ⟨n, fun i l => ?_⟩))).trans (LinearMap.congr_fun inv (χ n x))
    induction i, l using Nat.le_induction with
    | base => rfl
    | succ i l h => exact (same i _ (kill i) x ⟨m.1, mono l m.2⟩).trans h
  refine ⟨lim ∘ₗ germ ∘ₗ LinearMap.pi χ, fun x i => ?_, k, (key 0 _ ⟨isIntegral_den g, (K 0).mul_mem (natCast_mem _ _) mem⟩).trans e⟩
  obtain ⟨n, rfl⟩ := all.le (i.tower_top (A := ℚ)).isAlgebraic
  have m : a n ∈ integers (K (n + 1)) := ⟨i, IntermediateField.subset_adjoin _ _ (.inr ⟨n, n.lt_succ_self, rfl⟩)⟩
  exact key _ _ m ▸ kill _ _ m

end Chars
end FiniteCoverTheory.Isolation
