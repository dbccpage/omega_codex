import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Fourier
import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Member

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Characters Filter

variable {p g : ℕ} [hp : Fact p.Prime]

section Transforms

variable {E X : Type} [Group E] [AddCommGroup X]

theorem cosetInduction_mem_transforms {Q L : Subgroup E} [Q.Normal] [(L.subgroupOf Q).FiniteIndex] (e : E)
    {f : X → L → PadicAlgCl p} (h : ∀ l, (f · l) ∈ transforms p X) (y : Q) :
    (fun x => cosetInduction Q e (f x) y) ∈ transforms p X := by
  have := Fintype.ofFinite (Q ⧸ L.subgroupOf Q)
  simp only [cosetInduction, twistedInduction, finsum_eq_sum_of_fintype]
  refine sum_mem_transforms fun i => ?_
  unfold extendByZero
  split_ifs
  exacts [h _, zero_mem _]

theorem riemannSum_mem_transforms [TopologicalSpace E] (a : Iwasawa p E) (N : OpenNormalSubgroup E)
    {f : X → E → PadicAlgCl p} (h : ∀ y, (f · y) ∈ transforms p X) :
    (fun x => riemannSum a N (f x)) ∈ transforms p X :=
  sum_mem_transforms fun y => Subalgebra.smul_mem _ (h y.out) _

end Transforms

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}
  {e : Φ.group}

theorem exists_cosetInduction_eq_trace {W : Subgroup Φ.group} [hW : W.Normal]
    (h : IsOpenIn W (derived Φ.kernel 1)) {ε : AddChar (ZMod p) (PadicAlgCl p)} (hε : Function.Injective ε)
    {ξ : Characters p W} (he : act e ξ = ξ)
    (hfree : ∀ z ∈ derived Φ.kernel 1, e * z * e⁻¹ * z⁻¹ ∈ W → act z ξ = ξ → z ∈ W) :
    ∃ (n : ℕ) (V : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
      (B : Matrix (Fin n) (Fin n) (PadicAlgCl p)), 0 < n ∧ IsOpen (V.ker : Set (derived Φ.kernel 1)) ∧
      Submodule.span (PadicAlgCl p) (Set.range V) = ⊤ ∧ (∀ x, V (MulAut.conjNormal e x) * B = B * V x) ∧
        ∀ x, cosetInduction (derived Φ.kernel 1) e (fun w => ε (ξ w)) x = (V x * B).trace := by
  have hφ : IsHomOn _ (extendByZero (derived Φ.kernel 1) fun w => ε (ξ w)) :=
    isHomOn_extendByZero _ (ε.toMonoidHom.comp ξ.toHom.toMonoidHom)
  have hN := (ξ.isOpenIn_ker.trans h).normalCore
  have := hN.finiteIndex (isClosed_derived_kernel Φ 1)
  obtain ⟨n, V, B, hn, hker, hV⟩ := hφ.exists_eq_trace (α := MulAut.conjNormal e)
    (fun x => by
      by_cases hx : x.1 ∈ W
      · rw [extendByZero_of_mem _ hx, extendByZero_of_mem _ (by exact hW.conj_mem _ hx e)]
        exact congrArg ε (ξ.act_eq_self_iff.1 he ⟨x, hx⟩)
      · rw [extendByZero_of_notMem _ hx, extendByZero_of_notMem _ fun h => hx (by
          simpa [mul_assoc] using hW.conj_mem' _ h e)])
    (fun s hs hes => hfree s s.2 hes (ξ.act_eq_self_iff.2 fun x => hε (by
      have := hs (⟨x, h.le x.2⟩ * s⁻¹)
      rwa [inv_mul_cancel_right, ← mul_assoc, extendByZero_of_mem _ (by exact hW.conj_mem _ x.2 s.1),
        extendByZero_of_mem _ (by exact x.2)] at this)))
    (ξ.ker.normalCore.subgroupOf _) fun x hx => by
      have : x.1 ∈ ξ.ker := ξ.ker.normalCore_le hx
      rw [extendByZero_of_mem _ (ξ.isOpenIn_ker.le this), ξ.mem_ker.1 (by exact this), ε.map_zero_eq_one]
  exact ⟨n, V, B, hn, Subgroup.isOpen_mono hker hN.isOpen, hV⟩

variable (h : Setting ρ Φ) (hdeep : DeepStep ρ Φ) (hfixed : FixedStep ρ Φ) (hirr : IrreducibleStep Φ)
  (he : IsGeneral ρ (Φ.proj e)) {a b : Iwasawa p Φ.kernel} (hab : AgreeOnIrreducibleMembers ρ Φ e a b)
  {N : Subgroup Φ.group} [N.Normal] (hN : IsOpenIn N Φ.kernel)
  (hconj : ∀ n ∈ N, ∃ y ∈ Φ.kernel, y⁻¹ * n * (e * y * e⁻¹) ∈ N ⊓ derived Φ.kernel 1)
include h hdeep hfixed hirr he hab hconj

theorem exists_norm_classMass_le (m : ℕ) : ∃ c ∈ Finset.Ioc 0 (N.relIndex Φ.kernel),
    ‖(classMass Φ a e N hN • (c : PadicAlgCl p)) ^ (2 * (p - 1)) -
      (classMass Φ b e N hN • (c : PadicAlgCl p)) ^ (2 * (p - 1))‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  have : Nonempty (OpenNormalSubgroup Φ.group) := ⟨⊤, Subgroup.normal_top⟩
  have : Nonempty (OpenNormalSubgroup Φ.kernel) := ⟨⊤, Subgroup.normal_top⟩
  have hW := isOpenIn_inf_derived hN
  obtain ⟨ε, hε⟩ := exists_injective_addChar p p
  obtain ⟨ξ, -, heξ, hfree⟩ := (hfixed e he).2 _ m hW
  choose n V B hn hopen hV hB ht using fun u : {u : Fin m → ZMod p // u ≠ 0} =>
    exists_cosetInduction_eq_trace hW hε (heξ u) (hfree u u.2)
  obtain ⟨S₀, H₀⟩ :=
    (eventually_all.2 fun u => eventually_agreeOn h hab (hn u) (hV u) hirr (hopen u) (hB u) hε).exists
  obtain ⟨ψ, hψ, heψ⟩ := (hfixed e he).1 S₀
  obtain ⟨k, H₁⟩ := (eventually_all.2 fun u => H₀ u ψ hψ heψ).exists
  obtain ⟨ζ, hζ⟩ := exists_injective_addChar p (p ^ (k + m))
  obtain ⟨O₀, hO₀⟩ := hN.exists_openNormal
  obtain ⟨O, hO, H₂⟩ := ((eventually_le_atBot O₀).and (eventually_all.2 fun u => eventually_all.2
    fun z : {z // ζ z ^ p ^ k ≠ 1} => H₁ u (k + m) (ζ z) (by
      rw [← ζ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ζ.map_zero_eq_one]) z.2)).exists
  obtain ⟨S₁, hS₁⟩ := exists_isDeep_le Φ h.two_le le_sup_left ((IsOpenIn.of_isOpen O.isOpen Φ.kernel).mono
    le_sup_right (sup_le (derived_kernel_le Φ 1) inf_le_right))
  obtain ⟨S, hS, H₃⟩ :=
    ((eventually_ge_atTop S₁).and (eventually_all.2 fun u => eventually_all.2 (H₂ u))).exists
  obtain ⟨L, hL, heL, η, heη, hη⟩ := hdeep e he S (k + m)
  have hη₁ := (hη 1 one_ne_zero).2
  choose r hr using fun x : L => exists_inv_mul_mem (hS₁ L _ (hη₁.mono hS) x.2)
  have H₄ := eventually_all.2 fun u => eventually_all.2 fun z => eventually_all.2
    fun v : {v : Fin (k + m + 1) → ZMod p // v ≠ 0} => H₃ u z L hL (fun x => (heL x).1) (η v) r (heη v)
      (fun c hc => η.map_smul c v ▸ (hη _ (smul_ne_zero hc v.2)).2) hr
  clear H₀ H₁ H₂ H₃
  have := hη₁.isOpenIn.finiteIndex Φ.isClosed_kernel
  have := hW.finiteIndex (isClosed_derived_kernel Φ 1)
  have : (L.subgroupOf Φ.kernel).Normal := ⟨fun x hx y => by
    simpa [Subgroup.mem_subgroupOf] using L.mul_mem (hL (commutator_mem_derived y.2 x.2)) hx⟩
  obtain ⟨c, hc, hle, hzero⟩ := exists_cosetInduction_eq (R := PadicAlgCl p) e hL hη₁.isOpenIn.le
    (fun x => (heL x).1) r (fun x => hO₀ ⟨hO (hr x).1, (hr x).2⟩) hconj
  obtain ⟨O', H, ha, hb⟩ :=
    (H₄.and ((eventually_riemannSum_class a e hN c).and (eventually_riemannSum_class b e hN c))).exists
  let F (a : Iwasawa p Φ.kernel) (x : _ × _ × _) := riemannSum a O' (cosetInduction Φ.kernel e fun l =>
    ε (η x.2.2 l) * ζ x.2.1 ^ ((ψ (r l)).toAdd.toZModPow (k + m)).val *
      cosetInduction (derived Φ.kernel 1) e (fun w => ε (ξ x.1 w)) (r l))
  have hF (a) : F a ∈ transforms p _ := by
    refine riemannSum_mem_transforms a O' (cosetInduction_mem_transforms e fun l => ?_)
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (comp_mem_transforms ε ?_)
      (Subalgebra.pow_mem _ (comp_mem_transforms ζ ?_) _))
      (cosetInduction_mem_transforms e (fun w => comp_mem_transforms ε ?_) _) <;> simp
  refine ⟨c, Finset.mem_Ioc.2 ⟨hc, hle⟩, ?_⟩
  have := norm_pow_sub_pow_le hζ (hF a) (hF b) fun u hu z hz v hv => by
    simpa only [← ht] using H ⟨u, hu⟩ ⟨z, hz⟩ ⟨v, hv⟩
  simpa only [F, Prod.fst_zero, Prod.snd_zero, map_zero, Characters.zero_apply, AddChar.map_zero_eq_one,
    one_pow, one_mul, hzero, ha, hb] using this

theorem classMass_pow_eq : classMass Φ a e N hN ^ (p - 1) = classMass Φ b e N hN ^ (p - 1) := by
  have key := exists_norm_classMass_le h hdeep hfixed hirr he hab hN hconj
  have := hp.out.two_le
  have := h.ne_two
  refine pow_sub_one_eq PadicInt.toZMod (fun _ => toZMod_eq_zero_iff) (n := 2 * (p - 1)) (hp.out.not_dvd_mul
    (Nat.not_dvd_of_pos_of_lt two_pos (by omega)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) ?_
  contrapose! key
  refine Eventually.exists (f := atTop) ((eventually_all_finset _).2 fun c hc =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one p)).eventually_lt_const ?_)
  rw [norm_sub_pos_iff, smul_pow, smul_pow, Algebra.smul_def, Algebra.smul_def]
  exact (mul_left_injective₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Finset.mem_Ioc.1 hc).1.ne'))).ne
    ((Iwasawa.algebraMap_padicAlgCl_injective p).ne key)

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
