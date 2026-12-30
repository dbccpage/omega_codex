import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.LocalInvariants
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p] {η : F.G → ZMod p} {ξ c : F.G → k}
open BaseChange₃ BaseChange₃.UnitsAndCharacters

theorem fn_cst (φ : k →+ ZMod p) (x : k) (g) : φ (x * cst k η g) = φ x * η g := by
  rw [cst_eq, ← nsmul_eq_mul', map_nsmul]; simp [mul_comm]
variable (p) in
theorem fn_ext {x y : k} (h : ∀ φ : k →+ ZMod p, φ x = φ y) : x = y :=
  let _ := ZMod.algebra k p
  eval_apply_injective (ZMod p) (LinearMap.ext fun φ => h φ.toAddMonoidHom)
theorem fn_mem (h : ξ ∈ S.homs k) (φ : k →+ ZMod p) : φ ∘ ξ ∈ S.homs (ZMod p) := ⟨by simp [h.1], fun g m => by simp [h.2 g m]⟩

variable (k) in
theorem exists_dual (V : Submodule (ZMod p) (F.G → ZMod p)) [Module.Finite (ZMod p) V] : ∃ (ι : Type) (_ : Fintype ι) (η : ι → V) (g : ι → F.G),
    (∀ f : V, ∑ i, f.1 (g i) • η i = f) ∧ ∀ ξ : F.G → k, (∀ φ : k →+ ZMod p, φ ∘ ξ ∈ V) → ∑ i, ξ (g i) • cst k (η i).1 = ξ := by
  have b := finBasis (ZMod p) V
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 <| FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (L := fun g => LinearMap.proj g ∘ₗ V.subtype) (K := b.coord i) fun f h => by
      simp [show f = 0 from Subtype.ext (funext ((Submodule.mem_iInf _).1 h))]
  have K (f : V) : ∑ i : Σ i, (c i).support, f.1 i.2 • c i.1 i.2 • b i.1 = f := by
    refine (Fintype.sum_sigma _).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr f))
    rw [← b.coord_apply, ← hc, Finsupp.sum, ← (c i).support.sum_coe_sort]
    simp [Finset.sum_smul, smul_smul, mul_comm]
  exact ⟨_, _, _, _, K, fun ξ h => funext fun g => fn_ext p fun φ => by simpa [fn_cst] using congr($(K ⟨_, h φ⟩).1 g)⟩

theorem homs_cont (h : ξ ∈ S.homs k) : IsCont A ξ := by
  obtain ⟨ι, _, η, g, -, H⟩ := exists_dual k (S.homs (ZMod p))
  rw [← H ξ (fn_mem h)]
  exact Finset.sum_induction _ (IsCont A) (fun _ _ a b => a.add b) (.const 0) fun i _ => (IsCont.const (ξ (g i))).mul (cst_hom A k (η i).2).cont

section
open Iwasawa Fld.Lev
variable (S) in
def Fn (f : F.G → ZMod p) : Prop := ∃ c : C(S.LevelClassGroup, ZMod p), f = c ∘ S.toCl
theorem Fn.one : Fn S 1 := ⟨1, rfl⟩
theorem Fn.mul {f} : Fn S η → Fn S f → Fn S (η * f) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
theorem Fn.hom (h : η ∈ S.homs (ZMod p)) : Fn S η :=
  have := Fld.zpFinite_zmod (p := p)
  let ⟨f, e⟩ := S.mem_homs_iff.1 h
  ⟨⟨_, continuous_toAdd.comp (IsFiniteZpModule.continuous f)⟩, funext e⟩
theorem Fn.val : Fn S η → S.IsFn fun g => (η g).val := by
  rintro ⟨a, rfl⟩; exact ⟨.comp ⟨fun x => x.val, continuous_of_discreteTopology⟩ a, rfl⟩

variable (S k) in
theorem exists_der : ∃ D : (F.G → k) →ₗ[k] Derivation k (Iwasawa k S.LevelClassGroup) (Iwasawa k S.LevelClassGroup),
    (∀ ξ ∈ S.homs k, ∀ g, D ξ (Iwasawa.of k (S.toCl g)) = ξ g • Iwasawa.of k (S.toCl g)) ∧
    ∀ η ∈ S.homs (ZMod p), ∀ f, Fn S f → ∀ μ, S.der μ (η * f) = S.der (D (cst k η) μ) f := by
  have p0 : (p : Iwasawa k S.LevelClassGroup) = 0 := by rw [← _root_.map_natCast (algebraMap k _), CharP.cast_eq_zero, _root_.map_zero]
  have eq {x y} (h : (p : Iwasawa k S.LevelClassGroup) ∣ x - y) : x = y := by simpa only [p0, zero_dvd_iff, sub_eq_zero] using h
  have K (η : S.homs (ZMod p)) : ∃ D : Derivation k (Iwasawa k S.LevelClassGroup) (Iwasawa k S.LevelClassGroup), ∀ μ, D μ = S.der ((Pt.univ k S.LevelClassGroup).taylor μ) η := by
    have c := (isFn_val η.2).continuous
    refine ⟨.mk' ⟨⟨fun μ => S.der ((Pt.univ k S.LevelClassGroup).taylor μ) η, fun x y => ?_⟩, fun a x => ?_⟩ fun x y => ?_, fun _ => rfl⟩
    · rw [_root_.map_add]; exact moment_add_left _ _ c
    · simp only [Algebra.smul_def, _root_.map_mul, Pt.taylor_algebraMap]
      rw [← Algebra.smul_def]; exact moment_smul_left _ c _
    · simp [eq (der_mul _ _ η.2), Pt.univ, add_comm, mul_comm]
  choose d hd using K
  let d' := AddMonoidHom.mk' d fun a b => Derivation.ext fun μ => by simp [hd, eq (der_add _ a.2 b.2)]
  obtain ⟨ι, _, b, x, H₀, H⟩ := exists_dual k (S.homs (ZMod p))
  obtain ⟨D, hD⟩ : ∃ D : (F.G → k) →ₗ[k] _, ∀ ξ, D ξ = ∑ i, ξ (x i) • d (b i) :=
    ⟨Fintype.linearCombination k (fun i => d (b i)) ∘ₗ .funLeft k k x, fun _ => rfl⟩
  refine ⟨D, fun ξ h g => ?_, fun η h f hf μ => ?_⟩
  · rw [hD, ← congrFun (H ξ (fn_mem h)) g, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨c, e⟩ := isFn_val (b i).2
    rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hd, Pt.taylor_of, ← Algebra.smul_def, der, e, int_comp, moment_smul_left _ c.continuous,
      measureIntegral_of c.continuous, ← show _ = c (S.toCl g) from congrFun e g, _root_.map_natCast, Pi.smul_apply, smul_assoc, cst_eq, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
    rfl
  have : D (cst k η) = d ⟨η, h⟩ := by
    refine .trans ?_ (congrArg d' (H₀ ⟨η, h⟩))
    rw [hD, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cst_eq, Nat.cast_smul_eq_nsmul]
    exact (map_nsmul d' _ _).symm.trans (congrArg _ (by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]))
  have e := ((Fn.hom h).mul hf).val.p_dvd_int_sub μ ((isFn_val h).mul hf.val) fun g => by
    simp only [Pi.mul_apply, _root_.map_mul, _root_.map_natCast, ZMod.natCast_zmod_val]
  rw [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at e
  have t : RingHom.id _ = Pt.taylor (aug k S.LevelClassGroup).toRingHom := ringHom_ext' (IsLocalRing.maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun g u => by simpa using u.map (aug k _)) (by simp) (by simp [Pt.taylor_of, Pt.coe_chr])
  have m := moment_moment_taylor₂ μ (isFn_val h).continuous hf.val.continuous (aug k S.LevelClassGroup).toRingHom
  rw [← t] at m
  rw [this, hd]; exact e.trans m.symm
end

variable (hS : S.Full)
include hS
theorem kummer_mem_homs {a} (h : a ∈ S.U) : S.kummerClass a ∈ S.homs (ZMod p) := (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hS) h).1

theorem exists_U₀ {η} (h : η ∈ S.homs ℤ_[p]) : ∃ a ∈ S.U₀, S.kummerClass a = bar η := by
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU (BaseChange₃.hypU_of_full hS) (η := bar η) ⟨by simp [bar, h.1], fun g m => by simp [bar, h.2 g m]⟩
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  exact ⟨a, ⟨ha, fun g o => by simp [e, bar, hf, (f.isOfFinOrder o).eq_one']⟩, e⟩

variable (w : Wild v)
theorem exists_proj (x : v.H) : ∃ a : S.U, S.proj ⟨v, w.mem S⟩ a = x := by
  refine surjective_of_chars (p := p) ((S.proj ⟨v, w.mem S⟩).toMonoidHom.comp S.U.subtype) (fun χ m z x => ?_) x
  obtain ⟨s, hs⟩ := (BaseChange₃.hypU_of_full hS).split
  have c := comp_mem_additiveCharacters m (S.proj ⟨v, w.mem S⟩)
  have e (y) : χ (S.proj ⟨v, w.mem S⟩ (s (S.art y))) = χ (S.proj ⟨v, w.mem S⟩ y) :=
    sub_eq_zero.1 ((additiveCharacter_div c _ _).symm.trans (z ⟨s (S.art y) / y, S.mem_U.2 (by simp [hs])⟩))
  have van (u) (a : u ∈ S) (n : v ≠ F.prime u) (g : F.G) (b : ↑g ∈ u.D) : χ (S.proj ⟨v, w.mem S⟩ (s (S.toCl g))) = 0 := by
    rw [← S.artin_loc a g b, e, Fld.Lev.loc, S.proj_incl_of_ne n, additiveCharacter_one m]
  obtain ⟨t, ht⟩ := hS.l1 _ (comp_mem_homs (comp_mem_additiveCharacters c s)) fun u a d => van u a fun h =>
    Deep.not_wild (by rw [h, Deep, ← F.mover_smul]; exact d.smul (F.mover_mem u)) w
  have K (u) (a : u ∈ pPlaces p) (n : v ≠ F.prime u) : F.IsWitness u → t = 0 := fun ⟨g, b, ne⟩ =>
    (mul_eq_zero_iff_right ne).1 ((congrFun ht g).symm.trans (van u (S.isLevel.pPlaces_subset a) n g b))
  obtain ⟨u, a, b⟩ := hS.witness
  obtain ⟨u', a', b'⟩ := hS.witnessBar
  obtain rfl : t = 0 := (ne_or_eq v (F.prime u)).elim (K u (E.P_subset a) · b) fun h =>
    K u' a'.1 (fun h' => a'.2 (Mx.up_prime.1 (h.symm.trans h' ▸ Mx.up_prime.2 a))) b'
  simpa [e, S.proj_incl ⟨v, w.mem S⟩] using congrFun ht (S.out (S.art (S.incl v x)))

theorem mem_span_kummerClass_of_wild_eq_zero (dp : S.IsDeep) (h : ξ ∈ S.homs k) (z : ∀ u, Wild u → ∀ g ∈ Dec u, ξ g = 0) :
    ξ ∈ Submodule.span k (.range fun a : {a : S.U₀ // S.proj ⟨v, w.mem S⟩ a = 1} => cst k (S.kummerClass a.1)) := by
  obtain ⟨ι, _, η, g, -, H⟩ := exists_dual k (S.homs (ZMod p) ⊓ .pi {g | ∃ u, Wild u ∧ g ∈ Dec u} fun _ => ⊥)
  rw [← H ξ fun φ => ⟨fn_mem h φ, fun g ⟨u, a, b⟩ => by simp [z u a g b]⟩]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨η, h, z⟩ := η i
  have U := BaseChange₃.hypU_of_full hS
  obtain ⟨η, m, rfl⟩ := BaseChange₃.exists_lift hS h fun u a d g b _ => by
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
    let γ : F.G := ⟨_, F.mover_mem u⟩
    have := z (γ * g * γ⁻¹) ⟨F.prime u, mem_wildLev.1 ((wildLev F).prime_mem_primes.2 ((dp u a).resolve_right d)), (Fld.Lev.mover_conj_mem.2 ⟨b, g.2⟩).1⟩
    simpa [hf] using this
  obtain ⟨a, ha, e⟩ := exists_U₀ hS m
  obtain ⟨x, hx⟩ := (BaseChange₃.van_kummerClass_iff_of_hypU U ha.1 ⟨v, w.mem S⟩).1 fun g m => e ▸ z g ⟨v, w, m⟩
  obtain ⟨b, hb⟩ := exists_proj hS w x⁻¹
  have m := pow_mem b.2 p
  have e' : S.kummerClass (a * b ^ p) = S.kummerClass a := by rw [BaseChange₃.kummerClass_mul_of_hypU U ha.1 m, (BaseChange₃.kummerClass_eq_zero_iff_of_hypU U m).2 ⟨b, b.2, rfl⟩, add_zero]
  exact ⟨⟨⟨a * b ^ p, mul_mem ha.1 m, e' ▸ ha.2⟩, by simp [hb, hx]⟩, congrArg _ (e'.trans e)⟩

include w in
theorem exists_extend (hp : (p : A) ∈ nonunits A) (h : LHom A v c) (z : ∀ g ∈ Tors v, c g = 0) (φ : k →+ ZMod p) :
    ∃ a ∈ S.U₀, ∀ g ∈ Dec v, S.kummerClass a g = φ (c g) := by
  obtain ⟨χ, hχ⟩ := h.desc hp
  obtain ⟨n, q, s, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) v.H
  have tor (x) (o : IsOfFinOrder x) : χ x = 1 := by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [← cl_coe] at o ⊢
    exact (hχ ⟨g, g.2.2⟩ g.2.1).symm.trans (z ⟨g, g.2.2⟩ ⟨g.2.1, o⟩)
  choose l hl using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (φ (χ (s (.ofAdd (Pi.single i 1)))).toAdd)
  let L (x : Multiplicative (Fin n → ℤ_[p])) := x.toAdd ⬝ᵥ l
  have m : L ∈ Ch _ ℤ_[p] := fun x y => add_dotProduct x.toAdd y.toAdd l
  have m' : (fun x => PadicInt.toZMod (L x)) ∈ Ch _ (ZMod p) := fun x y => by simp [additiveCharacter_mul m]
  have key (x) : PadicInt.toZMod (L x) = φ (χ (s x)).toAdd := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom m', IsFiniteZpModule.continuous _⟩)
    (f' := ⟨φ.toMultiplicative.comp (χ.comp s.toMonoidHom), IsFiniteZpModule.continuous _⟩) fun i => (congrArg PadicInt.toZMod (single_one_dotProduct i l)).trans (hl i)) x
  obtain ⟨η, hη, H⟩ := BaseChange₃.exists_hom (S := S) (V := {u | u ∈ S ∧ u.IsDeep F.G}) (fun g hg u h => ⟨(S.smul_mem_iff hg).2 h.1, h.2.smul hg⟩) (fun _ => id)
    (fun η m z => hS.l1 η m fun u a b => z u ⟨a, b⟩) ((additiveCharacterHom m).comp (q.comp (S.proj ⟨v, w.mem S⟩)).toMonoidHom)
  obtain ⟨a, ha, ea⟩ := exists_U₀ hS hη
  refine ⟨a, ha, fun g hg => ?_⟩
  have : η g = L (q (S.proj ⟨v, w.mem S⟩ (S.loc v.place g))) := H v.place (S.mem_primes.1 (w.mem S)) (fun d => Deep.not_wild d.2 w) g hg
  rw [S.loc_place, S.proj_incl ⟨v, w.mem S⟩] at this
  have t := tor (s (q (cl _ _ g)) / cl _ _ g) (by simp [k, e])
  rw [map_div, div_eq_one] at t
  simp [ea, bar, this, key, t, hχ g hg]

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
