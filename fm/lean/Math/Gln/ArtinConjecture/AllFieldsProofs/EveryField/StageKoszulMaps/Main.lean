import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.CyclicPatchedModules

section Defs
variable {A ι : Type} [CommRing A] {r : ℕ} {Y : BoundarySequence A}
variable (Φ : Maps r Y) (p : ℕ) (𝔟 : Ideal A) (g : ℤ) (Z : Y.E ⟶ Y.E) (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (op : ι → Y.SequenceOperator) (own : Set ι)

structure CoreM : Prop where
  split : IsSplit Y.incl Y.proj
  augmentation_compatibility : IsChainMapMod 𝔟 g Φ.aug
  Theta_isChainMap : IsChainMapMod 𝔟 g Φ.Θ
  m_isChainMap : IsChainMapMod 𝔟 (-g - r) Φ.m
  iZero_isChainMap : IsChainMapMod 𝔟 (-g - r) Φ.i₀
  cap_isChainMap : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) ∧ IsChainMapMod 𝔟 (capDeg c) (Φ.capW c) ∧ IsChainMapMod 𝔟 (capDeg c) (Φ.capX c)
  cap_incl : ∀ c, Null 𝔟 (capDeg c) (Φ.capW c ∘[0] mat Y.incl - mat Y.incl ∘[capDeg c] Φ.capB c)
  cap_proj : ∀ c, Null 𝔟 (capDeg c) (Φ.capX c ∘[0] mat Y.proj - mat Y.proj ∘[capDeg c] Φ.capW c)
  Θ_incl : Null 𝔟 g (Φ.Θ ∘[0] mat Y.incl - mat Z ∘[g] Φ.aug)
  proj_m : Null 𝔟 (-g - r) (mat Y.proj ∘[-g - r] Φ.m - Φ.i₀)
  i₀_Z : Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat Z)
  mirror : ∀ η, deg η = r → Null 𝔟 0 (Φ.Θ ∘[r] word Φ.capW η ∘[-g - r] Φ.m - ∑ a, alt (some a :: η) • mat (dZ a))
  root : ∀ b, Φ.c b ^ (p - 1) - 1 ∈ 𝔟
  op_aug : ∀ ν, Inter 𝔟 g Φ.aug (op ν).B (Φ.c false • (op ν).E)
  op_capB : ∀ ν c, Inter 𝔟 (capDeg c) (Φ.capB c) (op ν).B (op ν).B
  op_i₀ : ∀ ν ∈ own, Inter 𝔟 (-g - r) Φ.i₀ (Φ.c true • (op ν).E) (op ν).X
  op_capX : ∀ ν ∈ own, ∀ c, Inter 𝔟 (capDeg c) (Φ.capX c) (op ν).X (op ν).X

structure KoszulMapLaws (polar : Set ι) (b : ℤ → ℕ) (φ : Finset (Fin r) → Mat Y.B Y.E) : Prop extends CoreM Φ p 𝔟 g Z dZ op own where
  cap_comm : ∀ c c', Null 𝔟 (capDeg c + capDeg c')
    (Φ.capB c ∘[capDeg c'] Φ.capB c' - (capDeg c * capDeg c').negOnePow • Φ.capB c' ∘[capDeg c] Φ.capB c)
  kos : ∀ J : Finset (Fin r), ∃ u : Aˣ, Null 𝔟 (g + J.card) (φ J - u • Φ.aug ∘[J.card] word Φ.capB (J.sort.map fun a => some a.succ))
  ends : ∀ ν ∈ polar, ∃ k : List (Cap r) → Mat Y.E Y.B, (∀ η, IsChainMapMod 𝔟 (-g - deg η) (k η)) ∧
    Null 𝔟 0 (mat (op ν).B - fun i => ∑ η ∈ words r (b i), (k η ∘[g] Φ.aug ∘[deg η] word Φ.capB η) i)
  pole : ∀ ν ∈ polar, ∀ ν' ∈ polar, ∃ k : List (Cap r) → Mat Y.W Y.E, (∀ η, IsChainMapMod 𝔟 (g + r - deg η) (k η)) ∧
    Null 𝔟 0 (mat (Y.proj ≫ (op ν).X ≫ (op ν').X) - fun i => ∑ η ∈ words r (b i), (word Φ.capX η ∘[-g - r] Φ.i₀ ∘[g + r - deg η] k η) i)
  one : ∀ ν ∈ polar, Φ.VanishesOnCommonKernel 𝔟 g 1 (∑ a, mat (dZ a) ∘[g] Φ.aug ∘[1] Φ.capB (some a) ∘[0] mat (op ν).B)
  two : ∀ ν ∈ polar, Φ.VanishesOnCommonKernel 𝔟 g 2 (mat (dZ 0) ∘[g] Φ.aug ∘[2] Φ.capB none ∘[0] mat (op ν).B)
end Defs

variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [NeZero q]

def wordDegreeBound (n r Bd D : ℕ) (i : ℤ) : ℕ := i.natAbs + Bd + D * n + 2 * r + 1

theorem padic_pow_sub_one {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) : ∃ t : ℤ_[p], (u : ℤ_[p]) ^ (p - 1) - 1 = p * t := by
  have h0 : PadicInt.toZMod ((u : ℤ_[p]) ^ (p - 1) - 1) = 0 := by
    have hu : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := fun h => by
      have := (u.isUnit.map (PadicInt.toZMod (p := p)))
      rw [h] at this; exact not_isUnit_zero this
    rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hu, sub_self]
  have hm : (u : ℤ_[p]) ^ (p - 1) - 1 ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact h0
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨t, by rw [← ht, mul_comm]⟩

theorem root_mem {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℤ_[p] R] {𝔟 : Ideal R} (hp : (p : R) ∈ 𝔟) (u : ℤ_[p]ˣ) {c : R}
    (h : (p : R) ∣ c - 1) : (algebraMap ℤ_[p] R u * c) ^ (p - 1) - 1 ∈ 𝔟 := by
  obtain ⟨t, ht⟩ := padic_pow_sub_one u
  obtain ⟨s, hs⟩ := h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have e1 : Ideal.Quotient.mk 𝔟 c = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔟), ← map_sub, hs, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul]
  have e2 : Ideal.Quotient.mk 𝔟 (algebraMap ℤ_[p] R u) ^ (p - 1) = 1 := by
    have := congrArg (fun x => Ideal.Quotient.mk 𝔟 (algebraMap ℤ_[p] R x)) ht
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul, sub_eq_zero] at this
    exact this
  rw [map_sub, map_pow, map_mul, e1, mul_one, e2, map_one, sub_self]

theorem cap_zeta_T {p q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S T : Set (Pl K)}
    {la : (Af K)ˣ → R} {k : ℕ} [NeZero q] {N : ℕ} {W W' : Type} [AddCommGroup W] [Module (Cyc R q) W] [AddCommGroup W'] [Module R W']
    {w : W →ₛₗ[(Cyc.aug R q).toRingHom] W'} {Ψ : OrdinaryCoefficientSystem N K (Cyc R q) W} {Ψ' : OrdinaryCoefficientSystem N K R W'} (h : FrameConstruction.Good X S w Ψ Ψ') (c : IsCyc R q)
    {cap : ArtinAllFields.Ch.Sys.Ch Ψ' → ArtinAllFields.Ch.Sys.Ch Ψ'} (bo : IsIteratedBockstein R q (change w Ψ Ψ') k cap) (κ : X.KroneckerData R) (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) :
    FrameConstruction.Sim R (fun x => X.zeta T (kernel κ N N) la Ψ' (cap x)) fun x => cap (X.zeta T (kernel κ N N) la Ψ' x) := by
  obtain ⟨κ', e⟩ := FrameConstruction.exists_isKroneckerKernelImage κ h.tgt.nil (algebraMap R (Cyc R q))
  have a (x) : (Cyc.aug R q).toRingHom (algebraMap R _ x) = x := (Cyc.aug R q).commutes x
  have cl' := FrameConstruction.cls_map cl (algebraMap R (Cyc R q))
  refine .of (h.isRed.iteratedBockstein_natural_up_to_homotopy c h.isRed bo bo ((h.src.mono lev le).hom κ' cl') .zero fun x => ?_)
  simpa only [a] using (h.zeta (κ := κ') (κ' := κ) (fun _ _ _ _ => by rw [e, a]) lev le cl' x).symm

theorem unit_lift {R : Type} [CommRing R] [IsLocalRing R] {𝔟 : Ideal R} (ne : 𝔟 ≠ ⊤) {x : R} (h : IsUnit (Ideal.Quotient.mk 𝔟 x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (R ⧸ 𝔟)ˣ).val
  have e : Ideal.Quotient.mk 𝔟 (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, map_one, IsUnit.mul_val_inv, sub_self]
  have m : x * y - 1 ∈ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal ne (Ideal.Quotient.eq_zero_iff_mem.1 e)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x * y) with hu | hu
  · exact isUnit_of_mul_isUnit_left hu
  · exact absurd (by simpa [neg_sub] using hu.neg) ((IsLocalRing.mem_maximalIdeal _).1 m)

theorem deg_sort_map {r : ℕ} (J : Finset (Fin r)) : ArtinAllFields.CyclicPatchedModules.deg ((J.sort (· ≤ ·)).map fun a => (some a.succ : Cap r)) = J.card := by
  rw [ArtinAllFields.CyclicPatchedModules.deg, List.map_map]
  have : ∀ l : List (Fin r), ((l.map ((capDeg : Cap r → ℤ) ∘ fun a => some a.succ)).sum) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.sum_cons, ih, capDeg, add_comm]
  rw [this, Finset.length_sort]

theorem koszulMapLaws_of_comparison (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (κ : X.KroneckerData R) (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (𝔟 : Ideal R) (Bd : ℕ)
    (hδ : IsChar p S δ) (ba : IsBasis S u 0 τ ψ) (cl : IsClassFn S χ)
    (co : ∀ ζ, IsPrimitiveRoot ζ p → ∃ k, Meta.IsCocycle (q := q) X S ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩ ζ k)
    (ne : 𝔟 ≠ ⊤) (hp : (p : R) ∈ 𝔟) (V : Rep.{0} R (GroupTimesTorus n M K)) (φ : Finset (Fin r) → Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E)
    (br : Br X R κ S δ χ u τ ψ 𝔟 Bd V φ)
    {ι : Type} (T : ι → Set (Pl K)) (la : ι → (Af K)ˣ → R) (lev : ∀ ν, IsLev p (T ν)) (le : ∀ ν, S ⊆ T ν) (hcl : ∀ ν, IsClassFn (T ν) (la ν)) :
    let Z T la : End (chainBoundarySequence X S B δ V).E := ((Oper.zeta X S T (kernel κ n n) la).nat _ _).app V
    ∃ (Φ : Maps r (chainBoundarySequence X S B δ V)) (op : ι → (chainBoundarySequence X S B δ V).SequenceOperator),
      KoszulMapLaws Φ p 𝔟 (deg K * n : ℕ) (Z S fun a => χ a⁻¹) (fun b => Z S fun a => (ψ b a).toAdd.val * χ a⁻¹) op {ν | T ν = S}
        {ν | T ν = S ∧ RankOneChains.IsPolar p S fun a => Ideal.Quotient.mk 𝔟 (la ν a * χ a)} (wordDegreeBound n r Bd (deg K)) φ ∧
      ∀ ν, (op ν).E = Z (T ν) (bdLetter κ (T ν) χ (la ν)) ∧ (op ν).W = ((Oper.zeta X S (T ν) (kernel κ _ _) (la ν)).nat _ _).app V := by
  intro Z
  classical
  have nil : IsNilpotent (p : R) := hδ.nil
  have ok := br.modp.ok
  obtain ⟨cB, hB⟩ := br.modp.exists_edgeCaps false
  obtain ⟨cW, hW⟩ := br.modp.exists_caps .univ
  obtain ⟨cY, hYc⟩ := br.modp.exists_caps {true}
  obtain ⟨mm, hmm, ⟨ω, JJ, I⟩, mi⟩ := br.modp.exists_base br.κ' br.control hW
  obtain ⟨cθ, hθ⟩ := theta_edge br.κ' ok false
  obtain ⟨aug, rep_augmentation⟩ := br.Bf.exists_rep br.E (f := cθ.val • br.H.aug false) ((FrameConstruction.hom_aug ok false).smul br.E.dg _).deg (deg K * n : ℕ)
  obtain ⟨Θ, rΘ⟩ := br.W.exists_rep br.E (isHom_theta ok (isKernel br.κ' _ _)).2.deg (deg K * n : ℕ)
  obtain ⟨mM, rm⟩ := br.E.exists_rep br.W hmm.deg (-(deg K * n : ℕ) - r)
  choose capB rB using fun i => br.Bf.exists_rep br.Bf (br.modp.hom_edgeCap hB i).deg (capDeg i)
  choose capW rW using fun i => br.W.exists_rep br.W (br.modp.hom_cap hW i).deg (capDeg i)
  choose capY rYm using fun i => br.Y.exists_rep br.Y (br.modp.hom_cap hYc i).deg (capDeg i)

  have kE : ∀ N, kernel br.κ' N N = fun s U => Ideal.Quotient.mkₐ ℤ_[p] 𝔟 (kernel κ N N s U) := fun N => funext₂ (br.km N N)
  obtain ⟨c₀, dvd₀, k₀⟩ := boundary_map κ nil n false
  obtain ⟨u₀, bd₀⟩ := k₀ (R ⧸ 𝔟) (Ideal.Quotient.mkₐ ℤ_[p] 𝔟) br.κ' kE
  have bdF : HasBdry br.κ' S n false (Ideal.Quotient.mk 𝔟 (algebraMap ℤ_[p] R u₀ * c₀)) := by
    have e : Ideal.Quotient.mk 𝔟 (algebraMap ℤ_[p] R u₀ * c₀) = (u₀ : ℤ_[p]) • Ideal.Quotient.mkₐ ℤ_[p] 𝔟 c₀ := by
      rw [map_mul, Algebra.smul_def]; rfl
    rw [e]; exact bd₀ S
  have nil' : IsNilpotent (p : R ⧸ 𝔟) := FrameConstruction.nil_map nil (Ideal.Quotient.mk 𝔟)
  obtain ⟨κc, kc⟩ := FrameConstruction.exists_isKroneckerKernelImage br.κ' nil' (algebraMap (R ⧸ 𝔟) (Cyc (R ⧸ 𝔟) q))
  obtain ⟨c₁, dvd₁, k₁⟩ := boundary_map κ nil n true
  obtain ⟨u₁, bd₁⟩ := k₁ (Cyc (R ⧸ 𝔟) q) ⟨(algebraMap (R ⧸ 𝔟) (Cyc (R ⧸ 𝔟) q)).comp (Ideal.Quotient.mk 𝔟), FrameConstruction.alg_map nil _⟩ κc
    fun N => funext₂ fun s U => by rw [kc, br.km]; rfl
  have bdT : HasBdry κc S n true (algebraMap (R ⧸ 𝔟) (Cyc (R ⧸ 𝔟) q) (Ideal.Quotient.mk 𝔟 (algebraMap ℤ_[p] R u₁ * c₁))) := by
    convert bd₁ S using 1
    rw [map_mul, map_mul, Algebra.smul_def]
    congr 1
  let cc : Bool → R := fun b => cond b (algebraMap ℤ_[p] R u₁ * c₁) (algebraMap ℤ_[p] R u₀ * c₀)
  let ZW : ι → End (chainBoundarySequence X S B δ V).W := fun ν => ((Oper.zeta X S (T ν) (kernel κ (n + 1) (n + 1)) (la ν)).nat _ _).app V
  let ZX : ι → End (chainBoundarySequence X S B δ V).X := fun ν => ((Oper.zeta X S (T ν) (kernel κ (n + 1) (n + 1)) (la ν)).nat _ _).app V
  have zp : ∀ ν, ZW ν ≫ (chainBoundarySequence X S B δ V).proj = (chainBoundarySequence X S B δ V).proj ≫ ZX ν := fun ν => br.zProj (T ν) (la ν) (lev ν) (le ν) (hcl ν)
  let ZB : ι → End (chainBoundarySequence X S B δ V).B := fun ν => kerMap (ZW ν) (zp ν)
  have zi : ∀ ν, ZB ν ≫ (chainBoundarySequence X S B δ V).incl = (chainBoundarySequence X S B δ V).incl ≫ ZW ν := fun ν => rfl
  let op : ι → (chainBoundarySequence X S B δ V).SequenceOperator := fun ν => ⟨Z (T ν) (bdLetter κ (T ν) χ (la ν)), ZB ν, ZW ν, ZX ν, zi ν, zp ν⟩
  let Φ : Maps r (chainBoundarySequence X S B δ V) := ⟨aug, Θ, mM, mat (chainBoundarySequence X S B δ V).proj ∘[-(deg K * n : ℕ) - r] mM, capB, capW, capY, cc⟩
  refine ⟨Φ, op, ?_, fun ν => ⟨rfl, rfl⟩⟩

  have : IsLocalRing R := (inferInstance : IsSt p R).isLocal
  have clinv : IsClassFn S fun a => (χ a⁻¹ : R) := by simp only [map_inv]; exact FrameConstruction.cls_map cl fun y => (y⁻¹ : Rˣ).val
  have clψ (a : Fin (r + 1)) : IsClassFn S fun x => ((ψ a x).toAdd.val : R) * χ x⁻¹ := by
    simp only [map_inv]; exact FrameConstruction.cls_map₂ (ba.cls a) cl fun y z => ((Multiplicative.toAdd y).val : R) * (z⁻¹ : Rˣ).val
  have hl1 : (fun x => Ideal.Quotient.mk 𝔟 ((χ x⁻¹ : R) * χ x)) = fun _ => (1 : R ⧸ 𝔟) := funext fun x => by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
  have rZ : FrameConstruction.Rep br.E br.E 0 (mat (Z S fun a => χ a⁻¹)) (X.zeta S (kernel br.κ' n n) (fun _ => 1) br.H.low) := by
    have h := br.zE S _ hδ.lev le_rfl clinv; rwa [hl1] at h
  have edge : FrameConstruction.Sim (R ⧸ 𝔟) (fun x => br.H.theta (kernel br.κ' n (n + 1)) (FrameConstruction.endIn br.H 1 false x))
      (fun x => X.zeta S (kernel br.κ' n n) (fun _ => 1) br.H.low (cθ.val • br.H.aug false x)) :=
    (FrameConstruction.Sim.of hθ).congr (fun _ => rfl) fun x => by simp [FrameConstruction.eps_one X br.modp.ch, map_smul]
  have ri := (br.proj.comp rm).cast (-(deg K * n : ℕ) - r)
  have rdZ (a : Fin (r + 1)) : FrameConstruction.Rep br.E br.E 0 (mat (Z S fun x => ((ψ a x).toAdd.val : R) * χ x⁻¹))
      (X.zeta S (kernel br.κ' n n) (fun x => ((ψ a x).toAdd.val : R ⧸ 𝔟)) br.H.low) := by
    have h := br.zE S _ hδ.lev le_rfl (clψ a)
    rwa [show (fun x => Ideal.Quotient.mk 𝔟 (((ψ a x).toAdd.val : R) * χ x⁻¹ * χ x)) = fun x => ((ψ a x).toAdd.val : R ⧸ 𝔟) from funext fun x => by
      rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one, map_natCast]] at h
  have dz (η : List (Cap r)) (a : Fin (r + 1)) := (rdZ a).zsmul (alt (some a :: η))

  have clmk (ν : ι) : IsClassFn (T ν) (fun x => Ideal.Quotient.mk 𝔟 (la ν x * χ x)) := FrameConstruction.cls_map (FrameConstruction.cls_mul cl (le ν) (hcl ν)) _
  have clbd (ν : ι) : IsClassFn (T ν) (bdLetter κ (T ν) χ (la ν)) := by
    convert FrameConstruction.cls_map₂ (FrameConstruction.cls_eps X (lev ν) nil) (isClassFn_bval_of_isClassFn (χ := fun x => (χ x : R)) κ (lev ν) nil (hcl ν)) (fun a b => a.val * b) using 2 with x
    rw [boundaryValue, ← mul_assoc, FrameConstruction.inv_val, one_mul]; rfl
  have leq (ν : ι) : (fun x => Ideal.Quotient.mk 𝔟 (bdLetter κ (T ν) χ (la ν) x * χ x)) = FrameConstruction.bv (T ν) (fun x => Ideal.Quotient.mk 𝔟 (la ν x * χ x)) br.κ' := by
    funext x
    have clh : IsClassFn (T ν) fun h => la ν (x * h) * (χ h : R) := FrameConstruction.cls_mul cl (le ν) (FrameConstruction.cls_shift (hcl ν) x)
    have e1 : (fun h => Ideal.Quotient.mk 𝔟 (la ν (x * h) * χ (x * h))) = fun h => Ideal.Quotient.mk 𝔟 (χ x) * Ideal.Quotient.mk 𝔟 (la ν (x * h) * χ h) :=
      funext fun h => by simp only [map_mul, Units.val_mul]; ring
    rw [FrameConstruction.bv, FrameConstruction.eps_one X br.modp.ch, Units.val_one, one_mul, e1, (FrameConstruction.lin_one br.κ' (lev ν) nil').smul _ (FrameConstruction.cls_map clh _), smul_eq_mul,
      FrameConstruction.one_map br.km (lev ν) nil clh, bdLetter, map_mul, mul_comm]
  have rBν (ν : ι) : FrameConstruction.Rep br.Bf br.Bf 0 (mat (ZB ν)) (X.zeta (T ν) (kernel br.κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la ν x * χ x)) (br.H.edge 1 false)) :=
    br.zB _ _ (lev ν) (le ν) (hcl ν) (ZB ν) (zi ν)
  have rXν (ν : ι) : FrameConstruction.Rep br.Y br.Y 0 (mat (ZX ν)) (X.zeta (T ν) (kernel br.κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la ν x * χ x)) (br.H.high 1 {true})) :=
    br.zY _ _ (lev ν) (le ν) (hcl ν)
  have rEν (ν : ι) : FrameConstruction.Rep br.E br.E 0 (mat (Z (T ν) (bdLetter κ (T ν) χ (la ν)))) (X.zeta (T ν) (kernel br.κ' n n) (FrameConstruction.bv (T ν) (fun x => Ideal.Quotient.mk 𝔟 (la ν x * χ x)) br.κ') br.H.low) := by
    have h := br.zE (T ν) _ (lev ν) (le ν) (clbd ν)
    rwa [leq ν] at h

  refine
    { split := br.split
      augmentation_compatibility := rep_augmentation.isChainMap_of_rep ((FrameConstruction.hom_aug ok false).smul br.E.dg _)
      Theta_isChainMap := rΘ.isChainMap_of_rep (isHom_theta ok (isKernel br.κ' _ _)).2
      m_isChainMap := rm.isChainMap_of_rep hmm
      iZero_isChainMap := ri.isChainMap_of_rep I.hom
      cap_isChainMap := fun c => ⟨(rB c).isChainMap_of_rep (br.modp.hom_edgeCap hB c), (rW c).isChainMap_of_rep (br.modp.hom_cap hW c), (rYm c).isChainMap_of_rep (br.modp.hom_cap hYc c)⟩
      cap_incl := fun i => ((rW i).comp br.incl).null (br.incl.comp (rB i)) (br.modp.cap_endIn hB hW i).symm
      cap_proj := fun i => ((rYm i).comp br.proj).null (br.proj.comp (rW i)) (br.modp.cap_res hW hYc i).symm
      Θ_incl := (rΘ.comp br.incl).null (rZ.comp rep_augmentation) edge
      proj_m := fun i j _ => ⟨0, 0, by simp [Φ]⟩
      i₀_Z := (ri.comp rZ).null₀ (I.down br.κ')
      mirror := fun η e => ((rΘ.comp ((FrameConstruction.Rep.word rW η).cast r)).comp rm).null (FrameConstruction.Rep.sum Finset.univ (dz η)) (mi η e)
      root := fun b => by cases b; exacts [root_mem hp u₀ dvd₀, root_mem hp u₁ dvd₁]
      op_aug := fun ν => rep_augmentation.inter (rBν ν) ((rEν ν).hsmul (cc false))
        (((FrameConstruction.aug_zeta ok bdF (lev ν) (le ν) (clmk ν)).smul br.E.dg cθ.val).congr (fun _ => rfl) fun x => by
          simp only [LinearMap.smul_apply, map_smul]; exact smul_comm _ _ _)
      op_capB := fun ν c => (rB c).inter (rBν ν) (rBν ν) (cap_zeta_T ((br.modp.quo _).goodEdge false) br.modp.cyc (hB c) br.κ' (lev ν) (le ν) (clmk ν)).symm
      op_i₀ := fun ν hν => by
        have rE' := (rEν ν).hsmul (cc true)
        have rX' := rXν ν
        have cls := clmk ν
        replace hν : T ν = S := hν
        show Inter 𝔟 (-(deg K * n : ℕ) - r) (mat (chainBoundarySequence X S B δ V).proj ∘[-(deg K * n : ℕ) - r] mM) (cc true • Z (T ν) (bdLetter κ (T ν) χ (la ν))) (ZX ν)
        rw [hν] at rE' rX' cls ⊢
        exact ri.inter rE' rX' (I.zeta kc bdT cls).symm
      op_capX := fun ν hν c => by
        have rX' := rXν ν
        have cls := clmk ν
        replace hν : T ν = S := hν
        rw [hν] at rX' cls
        exact (rYm c).inter rX' rX' (FrameConstruction.Good.cap_zeta ((br.modp.quo _).goodHigh {true}) br.modp.cyc (hYc c) br.κ' cls).symm
      cap_comm := fun c c' => by
        have h := ((rB c).comp (rB c')).null (e := capDeg c + capDeg c') (((rB c').comp (rB c)).zsmul ((capDeg c * capDeg c').negOnePow : ℤ))
          ((ArtinAllFields.EF.BlockStep₂.cap_comm br.modp hB c c').congr (fun _ => rfl) fun x => (Units.smul_def _ _).symm)
        rw [Units.smul_def]; exact h
      kos := fun J => by
        obtain ⟨c, f, rf, sf⟩ := br.kos cB hB J
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((c * cθ⁻¹ : (R ⧸ 𝔟)ˣ) : R ⧸ 𝔟)
        have hu : IsUnit x := unit_lift ne (by rw [hx]; exact Units.isUnit _)
        refine ⟨hu.unit, ?_⟩
        have rw' := (FrameConstruction.Rep.word rB ((J.sort (· ≤ ·)).map fun a => some a.succ)).cast J.card (deg_sort_map J)
        have rA := (rep_augmentation.comp rw').smul x
        rw [Units.smul_def, IsUnit.unit_spec]
        exact rf.null rA (sf.congr (fun _ => rfl) fun y => by
          rw [hx, LinearMap.smul_apply, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, List.map_map]; rfl)
      ends := fun ν hν => by
        obtain ⟨hT, po⟩ := hν
        obtain ⟨k, hk, e⟩ := br.modp.polar_edge hB br.κ' po
        replace hk (η : List (Cap r)) : ArtinAllFields.Ch.IsHom ((deg K * n : ℕ) + ArtinAllFields.CyclicPatchedModules.deg η) ⇑(cθ⁻¹.val • k η) := (hk η).smul br.Bf.dg _
        choose kM rM using fun η => br.E.exists_rep br.Bf (hk η).deg (-(deg K * n : ℕ) - ArtinAllFields.CyclicPatchedModules.deg η)
        have rb := rBν ν
        rw [hT] at rb
        refine ⟨kM, fun η => (rM η).isChainMap_of_rep (hk η), rb.null_sum (fun η => (((rM η).comp rep_augmentation).comp (FrameConstruction.Rep.word rB η)).cast 0) fun i => ?_⟩
        obtain ⟨t, st, e'⟩ := e (wordDegreeBound n r Bd (deg K) i)
        refine ⟨t, st, fun x m => ?_⟩
        simp only [e' (-i) (by simp only [wordDegreeBound]; omega) x m, LinearMap.smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul]
      pole := fun ν hν ν' hν' => by
        obtain ⟨hT, po⟩ := hν
        obtain ⟨hT', po'⟩ := hν'
        obtain ⟨k, hk, e⟩ := I.pole kc hYc br.low po' po [] (by simp)
        choose kM rM using fun η => br.W.exists_rep br.E (hk η).deg ((deg K * n : ℕ) + r - ArtinAllFields.CyclicPatchedModules.deg η)
        have rx := rXν ν
        have rx' := rXν ν'
        rw [hT] at rx
        rw [hT'] at rx'
        exact ⟨kM, fun η => (rM η).isChainMap_of_rep (hk η), (br.proj.seq (rx.seq rx')).null_sum
          (fun η => (((FrameConstruction.Rep.word rYm η).comp ri).comp (rM η)).cast 0) fun i => ⟨_, e (wordDegreeBound n r Bd (deg K) i) (by simp only [wordDegreeBound]; omega), fun _ _ => rfl⟩⟩
      one := fun ν hν => by
        obtain ⟨hT, po⟩ := hν
        have rb := rBν ν
        rw [hT] at rb
        obtain ⟨d1, d2⟩ := ArtinAllFields.EF.BlockStep₂.differentialVanishesOnKernel_cap (B := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩) 𝔫.wild
          (fun v h => by have := B.le v; simp only [Blk.Has] at h; omega) co br.V' br.off br.fine br.hH br.modp hB br.κ' po
        obtain ⟨N, Θn, hN, hΘn, sN⟩ := d1
        obtain ⟨NM, rN⟩ := br.E.exists_rep br.E hN.deg (1 : ℤ)
        obtain ⟨ΘM, rΘM⟩ := br.W.exists_rep br.E (f := cθ.val • Θn) (hΘn.smul br.E.dg cθ.val).deg ((deg K * n : ℕ) + 1)
        refine ⟨NM, ΘM, rN.isChainMap_of_rep hN, rΘM.isChainMap_of_rep (hΘn.smul br.E.dg cθ.val), ?_⟩
        have rF := FrameConstruction.Rep.sum Finset.univ fun a => ((((rdZ a).comp rep_augmentation).comp ((rB (some a)).cast 1 (by simp [capDeg]))).comp rb).cast ((deg K * n : ℕ) + 1)
        have rG := (rF.sub ((rN.comp rep_augmentation).cast ((deg K * n : ℕ) + 1))).sub ((rΘM.comp br.incl).cast ((deg K * n : ℕ) + 1))
        obtain ⟨h, eh⟩ := sN.smul br.E.dg cθ.val
        refine rG.null₀ ⟨h, fun x => ?_⟩
        rw [← eh x]
        simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_add, sub_zero, sub_sub]
      two := fun ν hν => by
        obtain ⟨hT, po⟩ := hν
        have rb := rBν ν
        rw [hT] at rb
        obtain ⟨d1, d2⟩ := ArtinAllFields.EF.BlockStep₂.differentialVanishesOnKernel_cap (B := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩) 𝔫.wild
          (fun v h => by have := B.le v; simp only [Blk.Has] at h; omega) co br.V' br.off br.fine br.hH br.modp hB br.κ' po
        obtain ⟨N, Θn, hN, hΘn, sN⟩ := d2
        obtain ⟨NM, rN⟩ := br.E.exists_rep br.E hN.deg (2 : ℤ)
        obtain ⟨ΘM, rΘM⟩ := br.W.exists_rep br.E (f := cθ.val • Θn) (hΘn.smul br.E.dg cθ.val).deg ((deg K * n : ℕ) + 2)
        refine ⟨NM, ΘM, rN.isChainMap_of_rep hN, rΘM.isChainMap_of_rep (hΘn.smul br.E.dg cθ.val), ?_⟩
        have rF := ((((rdZ 0).comp rep_augmentation).comp ((rB none).cast 2 (by simp [capDeg]))).comp rb).cast ((deg K * n : ℕ) + 2)
        have rG := (rF.sub ((rN.comp rep_augmentation).cast ((deg K * n : ℕ) + 2))).sub ((rΘM.comp br.incl).cast ((deg K * n : ℕ) + 2))
        obtain ⟨h, eh⟩ := sN.smul br.E.dg cθ.val
        refine rG.null₀ ⟨h, fun x => ?_⟩
        rw [← eh x]
        simp only [map_smul, LinearMap.smul_apply, smul_add, sub_zero, sub_sub] }

end ArtinAllFieldsProofs.StageKoszulMapReduction
