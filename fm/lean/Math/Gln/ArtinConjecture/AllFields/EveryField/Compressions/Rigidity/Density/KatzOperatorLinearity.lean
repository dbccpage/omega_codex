import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Density.StoneWeierstrass
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CommutingMaps
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.RigidityDensity
open Filter IsLocalRing
open ArtinSoluble (NatHyperfilter)
open Pat (StageIndex₂ StageUltrafilter₃)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev}

variable (S) in
def cyc : C(S.LevelClassGroup, ℤ_[p]) := ⟨fun g => (S.desc F.ε g).1, Units.continuous_val.comp <|
  (S.toCl.continuous.isClosedMap.isQuotientMap S.toCl.continuous fun c => ⟨_, S.toCl_out c⟩).continuous_iff.2
    (((ArtinSoluble.eps p).continuous.comp continuous_subtype_val).congr fun g => (S.desc_toCl S.has_ε g).symm)⟩
theorem cyc_toCl (g) : cyc S (S.toCl g) = F.ε g := congrArg Units.val (S.desc_toCl S.has_ε g)

theorem cyc_mem : cyc S ∈ small p S.LevelClassGroup 1 := by
  refine ⟨⟨by simp [cyc], by simp [cyc]⟩, fun x y o => congrArg Units.val ?_, cyc S - 1, by simp⟩
  obtain ⟨c, h, -, -, e, -⟩ := F.exists_cyc
  obtain ⟨f, k⟩ := (Fld.Lev.mem_homs_iff _).1 (h S)
  have : f (x⁻¹ * y) = 1 := (f.isOfFinOrder o).eq_one'
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← S.toCl_out (x⁻¹ * y), S.desc_toCl S.has_ε, ← e]
  generalize x⁻¹ * y = g at this
  first | simp [k, this]; done | simp [← k, this]

section
variable {A M k : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] (mp : (p : A) ∈ maximalIdeal A)
include mp

theorem krull {V : Submodule A M} (fg : V.FG) (y) (h : ∀ c : ℕ, c ≠ 0 → ∃ z ∈ V, y + c • z = 0) : y = 0 := by
  have := Module.Finite.iff_fg.2 fg
  lift y to V using (h 1 one_ne_zero).elim fun z h => eq_neg_of_add_eq_zero_left h.2 ▸ neg_mem (nsmul_mem h.1 _)
  refine Submodule.coe_eq_zero.2 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := V) (maximalIdeal A) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun e => ?_))
  obtain ⟨z, m, h⟩ := h _ (NeZero.ne (p ^ e))
  convert neg_mem (Submodule.smul_mem_smul (Ideal.pow_mem_pow mp e) (Submodule.mem_top (x := (⟨z, m⟩ : V)))) using 1
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact Subtype.ext (eq_neg_of_add_eq_zero_left h)

open Finsupp in
theorem test' {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ArtinSoluble.IsFiniteZpModule p G] {ε} (mε : ε ∈ small p G 1) [Module.Finite A M] {j : ℤ_[p] →+* A} (L : C(G, ℤ_[p]) →ₛₗ[j] M) (m : OpenSubgroup G × G → M) (hm : ∀ U (g : G), L (ind p (lc_mk U) g) = m (U, g)) :
    ∃ z : C(G, ℤ_[p]) → _, (∀ f, linearCombination A m (z f) = L f) ∧ ∀ (k : Type) [Field k] [CharZero k] (x : A →+* k) (Z F : _ → k),
      let v (F : _ → k) (z : OpenSubgroup G × G →₀ A) := z.sum fun c a => x a * F c
      (∀ y, linearCombination A m y = 0 → v Z y = 0 ∧ v F y = 0) →
      (∀ χ ∈ chars p G, v F (z χ) ≠ 0 → v F (z (ε * χ)) ≠ 0 → v F (z χ) * v Z (z (ε * χ)) = v F (z (ε * χ)) * v Z (z χ)) → 
      ∀ U : OpenSubgroup G, (∀ g, IsOfFinOrder g → g ∈ U) → ∀ ω : G ⧸ U.toSubgroup → ℤ, (∀ g h, ε g = ε h → ω g = ω h) →
      ∀ g, ∑ᶠ h : G ⧸ U.toSubgroup, (ω h - ω (g / h)) • F (U, (g / h).out) • Z (U, h.out) = 0 := by
  have ex (f) : ∃ z, linearCombination A m z = L f := (Submodule.Quotient.mk_eq_zero (linearCombination A m).range).1 <| krull mp Module.Finite.fg_top _ fun c n => by
    obtain ⟨U, h, e⟩ := (approx f n).exists
    refine ⟨Submodule.Quotient.mk (L h), trivial, (Submodule.Quotient.mk_eq_zero _ (x := L f + c • L h)).2 ?_⟩
    rw [← map_nsmul, ← map_add, e]
    exact finsum_induction (· ∈ (linearCombination A m).range.comap L) (zero_mem _) (fun _ _ => add_mem) (QuotientGroup.forall_mk.2 fun g => Submodule.smul_mem _ _ ⟨single (U, g) 1, by simp [hm]⟩)
  choose z hz using ex
  refine ⟨z, hz, fun k _ _ x Z F => ?_⟩
  intro v rel H U tors ω inv g
  let _ := x.toAlgebra; let _ := j.toAlgebra; let _ := (x.comp j).toAlgebra
  have : IsScalarTower ℤ_[p] A k := .of_algebraMap_eq' rfl
  have form (F : _ → k) (rel : ∀ y, linearCombination A m y = 0 → linearCombination A F y = 0) : ∃ (l : C(G, ℤ_[p]) →ₗ[ℤ_[p]] k) (V : Submodule A k), V.FG ∧ (∀ f, l f ∈ V) ∧
      (∀ f, l f = v F (z f)) ∧ ∀ q, l (ind p (lc_mk U) q) = F (U, q.out) := by
    have eq (a b) (h : linearCombination A m a = linearCombination A m b) : linearCombination A F a = linearCombination A F b := by
      rw [← sub_eq_zero, ← map_sub] at h ⊢; exact rel _ h
    have := Module.Finite.equiv (linearCombination A m).quotKerEquivRange.symm
    exact ⟨⟨⟨fun f => linearCombination A F (z f), fun f g => (eq _ (z f + z g) (by simp [hz])).trans ((linearCombination A F).map_add _ _)⟩, fun r f => (eq _ (j r • z f) (by simp [hz])).trans ((linearCombination A F).map_smul _ _)⟩,
      _, Submodule.fg_range ((linearCombination A m).ker.liftQ (linearCombination A F) rel), fun f => ⟨Submodule.Quotient.mk (z f), rfl⟩, fun _ => rfl,
      fun q => (eq _ (single (U, q.out) 1) (by simp [hz, ← hm])).trans (by simp)⟩
  obtain ⟨f, V, fg, mV, e, val⟩ := form F fun y h => (rel y h).2
  obtain ⟨f', V', fg', mV', e', val'⟩ := form Z fun y h => (rel y h).1
  have mem (a b) := Submodule.mul_mem_mul (mV a) (mV' b)
  have sep := krull mp (fg.mul fg')
  generalize V * V' = N at mem sep
  simpa only [val, val', smul_eq_mul] using rigid f f' (N := N.restrictScalars ℤ_[p]) mem sep
    ⟨fun c n h => by rw [LinearMap.mem_ker, map_nsmul] at h; simpa [n] using h, fun h => krull mp fg _ fun c n => let ⟨g, e⟩ := h c n; ⟨_, mV g, by rwa [← map_nsmul, ← map_add]⟩⟩
    mε (by simpa only [e, e']) U tors ω inv g

open Finsupp in
theorem test {D : Setting p} {S : D.K.Lev} [Module.Finite A M] {j : ℤ_[p] →+* A} (L : C(S.LevelClassGroup, ℤ_[p]) →ₛₗ[j] M) (m : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → M) (hm : ∀ U (g : S.LevelClassGroup), L (ind p (lc_mk U) g) = m (U, g)) :
    ∃ z : C(S.LevelClassGroup, ℤ_[p]) → _, (∀ f, linearCombination A m (z f) = L f) ∧ ∀ (k : Type) [Field k] [CharZero k] (x : A →+* k) (Z F : _ → k),
      let v (F : _ → k) (z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup →₀ A) := z.sum fun c a => x a * F c
      (∀ y, linearCombination A m y = 0 → v Z y = 0 ∧ v F y = 0) →
      (∀ χ ∈ chars p S.LevelClassGroup, v F (z χ) ≠ 0 → v F (z (cyc S * χ)) ≠ 0 → v F (z χ) * v Z (z (cyc S * χ)) = v F (z (cyc S * χ)) * v Z (z χ)) → LinkedModules.IsRigid S Z F :=
  (test' mp (cyc_mem (S := S)) L m hm).imp fun _ h => ⟨h.1, fun k _ _ x Z F a b U t ω inv => h.2 k x Z F a b U t ω fun g h e => by
    rw [← S.toCl_out g, ← S.toCl_out h] at e ⊢
    rw [cyc_toCl, cyc_toCl] at e; exact inv _ _ (Units.ext e)⟩
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {f g : C(S.LevelClassGroup, ℤ_[p])} {a b : ∀ i : StageIndex₂, (Af 𝔫.K)ˣ → R i.1}

variable (f a) in
structure Terms : Prop where
  cls : ∀ i : StageIndex₂, IsClassFn (𝔫.lev S i.2) (a i)
  lim : ∀ j x, ∀ᶠ m in NatHyperfilter, a (j, m) (x m) = algebraMap _ _ (f (𝔫.limCl S x))

variable {𝔫} in
theorem Terms.map₂ (h : Terms 𝔫 f a) (k : Terms 𝔫 g b) (u : ∀ j, R j → R j → R j) (v : C(S.LevelClassGroup, ℤ_[p]))
    (e : ∀ j x, u j (algebraMap _ _ (f x)) (algebraMap _ _ (g x)) = algebraMap _ _ (v x)) : Terms 𝔫 v fun i x => u i.1 (a i x) (b i x) :=
  ⟨fun i => ⟨(h.1 i).1.comp₂ (k.1 i).1 _, fun x y => congrArg₂ _ ((h.1 i).2 x y) ((k.1 i).2 x y), fun x y s => congrArg₂ _ ((h.1 i).3 x y s) ((k.1 i).3 x y s)⟩,
    fun j x => ((h.2 j x).and (k.2 j x)).mono fun _ h => (congrArg₂ _ h.1 h.2).trans (e ..)⟩

variable (R) in
theorem terms_ind (U : OpenSubgroup S.LevelClassGroup) (q) : Terms (R := R) 𝔫 (ind p (lc_mk U) q) fun i x => if MC.Th.cls 𝔫 U i.2 x = q then 1 else 0 :=
  ⟨fun i => Pat.cls_comp (MC.Th.cls_fn 𝔫 U i.2) fun c => if c = q then (1 : R i.1) else 0, fun j x => (MC.Th.cls_lim 𝔫 U x).mono fun m e => by simp [e]⟩

variable (nil : ∀ j, IsNilpotent (p : R j))
include nil

theorem exists_mod (j) : ∃ c : ℕ, c ≠ 0 ∧ ∀ {a b : ℤ_[p]}, ↑c ∣ a - b → algebraMap _ (R j) a = algebraMap _ _ b :=
  let ⟨e, z⟩ := nil j; ⟨p ^ e, NeZero.ne _, fun d => by simpa [z, sub_eq_zero] using map_dvd (algebraMap _ (R j)) d⟩

theorem lc_alg (j) : IsLocallyConstant (algebraMap ℤ_[p] (R j)) := (IsLocallyConstant.iff_eventually_eq _).2 fun a =>
  let ⟨_, n, h⟩ := exists_mod nil j; ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := nhds a))).eventually (near_dvd n)).mono fun _ => h

theorem terms_cyc : Terms 𝔫 (cyc S) fun i x => (ArtinAllFields.Cx.eps p .univ (R i.1) x).1 :=
  ⟨fun i => Pat.cls_comp (ArtinAllFields.Zeta.FrameConstruction.cls_eps 𝔫.X (𝔫.isLev S i.2) (nil i.1)) Units.val, fun j x => by
    obtain ⟨g, e, t⟩ := 𝔫.exists_artin x
    filter_upwards [t.eventually (((lc_alg nil j).comp_continuous Units.continuous_val).eventually_eq _)] with m h
    rw [e, cyc_toCl]; exact h⟩

theorem exists_chr (m : f ∈ chars p S.LevelClassGroup) : ∃ (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) (st : ∀ i : StageIndex₂, (Af 𝔫.K)ˣ →* (R i.1)ˣ), (∀ g, (χ g).1 = f g) ∧ (∀ i : StageIndex₂, IsClassFn (𝔫.lev S i.2) (st i)) ∧
    ∀ j (a : ℕ → (Af 𝔫.K)ˣ), ∀ᶠ m in NatHyperfilter, (st (j, m) (a m)).val = algebraMap ℤ_[p] _ (χ (𝔫.limCl S a)).val := by
  let χ : S.LevelClassGroup →* ℤ_[p] := ⟨⟨f, m.1⟩, m.2⟩
  choose st c l using fun j => 𝔫.exists_chrCl S (f := ((algebraMap _ (R j)).toMonoidHom.comp χ).toHomUnits) (.desc _ Units.val ((lc_alg nil j).comp_continuous f.continuous) Units.val_injective)
  exact ⟨⟨χ.toHomUnits, Units.continuous_iff.2 ⟨f.continuous, f.continuous.comp continuous_inv⟩⟩, fun i => st i.1 i.2, fun _ => rfl, fun i => c i.1 i.2, fun j a => (l j a).mono fun _ => congrArg Units.val⟩

theorem exists_lin {W A M : Type} [CommRing W] [Algebra ℤ_[p] W] [∀ j, Algebra W (R j)] [CommRing A] [AddCommGroup M] [Module A M] (κ : 𝔫.KroneckerClassFamily₂ W) {x : Sh.StageRingProduct R →+* A}
    (Ψ : 𝔫.Ops (N + 1) S R →ₛₗ[x] M) (ae : ∀ {T T'}, (∀ᶠ i in StageUltrafilter₃, T i = T' i) → Ψ T = Ψ T')
    (u : ∀ i : StageIndex₂, Sh.Oper (N + 1) (R i.1) 𝔫.X (𝔫.lev S i.2) →ₐ[R i.1] Sh.Oper (N + 1) (R i.1) 𝔫.X (𝔫.lev S i.2)) :
    ∃ (j : ℤ_[p] →+* A) (L : C(S.LevelClassGroup, ℤ_[p]) →ₛₗ[j] M), ∀ {f a} b, Terms 𝔫 f a → (∀ᶠ i in StageUltrafilter₃, ∀ x, a i x = b i x) → L f = Ψ fun i => u i (𝔫.katz (N + 1) S κ S b i) := by
  have ex (f : C(S.LevelClassGroup, ℤ_[p])) : ∃ a, Terms (R := R) 𝔫 f a := by
    choose c n e using exists_mod nil
    choose U d using fun j => (uniform f (n j)).exists
    exact ⟨_, fun i => Pat.cls_comp (MC.Th.cls_fn 𝔫 (U i.1) i.2) fun q => algebraMap _ (R i.1) (f q.out),
      fun j x => (MC.Th.cls_lim 𝔫 (U j) x).mono fun m h => e j (by rw [h]; exact d j _)⟩
  choose t ht using ex
  have same {f : C(S.LevelClassGroup, ℤ_[p])} {a} (b) (h : Terms 𝔫 f a) (e : ∀ᶠ i in StageUltrafilter₃, ∀ x, a i x = b i x) :
      Ψ (fun i => u i (𝔫.katz (N + 1) S κ S (t f) i)) = Ψ fun i => u i (𝔫.katz (N + 1) S κ S b i) := ae <| by
    have : ∀ᶠ i in StageUltrafilter₃, ∀ x, t f i x = a i x := Pat.StageUltrafilter₃.of_forall fun j => Pat.los fun x => (((ht f).2 j x).and (h.2 j x)).mono fun _ h => h.1.trans h.2.symm
    filter_upwards [this, e] with i h e
    rw [Sh.Num.katz, Sh.Num.katz, show t f i = b i from funext fun x => (h x).trans (e x)]
  obtain ⟨L, hL⟩ : ∃ L : C(S.LevelClassGroup, ℤ_[p]) → M, ∀ f, L f = Ψ fun i => u i (𝔫.katz (N + 1) S κ S (t f) i) := ⟨_, fun _ => rfl⟩
  have lin (r : ℤ_[p]) (f g) : L (r • f + g) = x (algebraMap _ _ r) • L f + L g := by
    rw [hL, hL, hL, same _ ((ht f).map₂ (ht g) (fun _ a b => algebraMap _ _ r * a + b) _ (by simp)) (.of_forall fun _ _ => rfl), ← Ψ.map_smulₛₗ, ← Ψ.map_add]
    refine congrArg Ψ (funext fun i => ?_)
    have std (f) := ArtinAllFields.Cx.Side.isStdZ (𝔫.isLev S i.2) (nil i.1) (Sh.StageRingComparison.isKernel (N := N + 1) (κ i.2) (nil i.1)) ((ht f).cls i)
    have := congrArg (u i) (Sh.Oper.zeta_linear (std f) (std g) subset_rfl (algebraMap _ _ r))
    rwa [map_add, map_smul] at this
  have add (f g) : L (f + g) = L f + L g := by simpa using lin 1 f g
  have zero : L 0 = 0 := by simpa using add 0 0
  exact ⟨x.comp (algebraMap _ _), ⟨⟨L, add⟩, fun r f => by simpa [zero] using lin r f 0⟩, fun b h e => (hL _).trans (same b h e)⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.RigidityDensity
