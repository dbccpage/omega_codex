import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.RankOneCapCommutation
open ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Zeta
variable {p q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

theorem cap_comm_one (ch : (p : R) = 0) (pow : ∃ e, q = p ^ (e + 1)) (cy : IsCyc R q) {τ τ' : Chr q K} (ok : RankOneChains.Ok p S (univ R τ))
    (ok' : RankOneChains.Ok p S (univ R τ')) (sm' : IsLocallyConstant (τ' ∘ part S)) {k k' : ℕ} {κ κ' : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch}
    (b : IsIteratedBockstein R q (RankOneChains.chg X S (univ R τ) (Cyc.aug R q).toRingHom 1) k κ)
    (b' : IsIteratedBockstein R q (RankOneChains.chg X S (univ R τ') (Cyc.aug R q).toRingHom 1) k' κ') :
    FrameConstruction.Sim R (fun x => κ' (κ x)) fun x => ((-(k' : ℤ)).negOnePow : ℤ) ^ k • κ (κ' x) := by
  have au (g : Multiplicative (ZMod q)) (a : R) : Cyc.aug R q (MonoidAlgebra.single g a) = a := by simp [Cyc.aug]
  obtain ⟨θ, hθ⟩ : ∃ θ : (Af K)ˣ →* (Cyc (Cyc R q) q)ˣ, ∀ x, (θ x).val = .single (τ' x) (univ R τ x).val :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun x => .single (τ' x) (univ R τ x).val, by simp [MonoidAlgebra.one_def]⟩, fun x y => by simp [MonoidAlgebra.single_mul_single]⟩,
      fun _ => rfl⟩
  have okθ : RankOneChains.Ok p S θ := ⟨ok.lev, by simpa only [map_natCast] using ok.nil.map (algebraMap (Cyc R q) (Cyc (Cyc R q) q)), fun _ =>
    .desc _ Units.val (by simpa only [Function.comp_def, hθ] using sm'.comp₂ (ok.smooth 0) fun g a => MonoidAlgebra.single g a.val) Units.val_injective⟩
  have e₀ (x) : (Cyc.aug R q).toRingHom (univ R τ (part S x)) = (1 : (Af K)ˣ →* Rˣ) (part S x) := au _ _
  have e₀' (x) : (Cyc.aug R q).toRingHom (univ R τ' (part S x)) = (1 : (Af K)ˣ →* Rˣ) (part S x) := au _ _
  have e₁ (x) : (Cyc.aug (Cyc R q) q).toRingHom (θ (part S x)) = univ R τ (part S x) := by simp [hθ, Cyc.aug]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Cyc (Cyc R q) q →+* Cyc R q, ∀ g a, Φ (.single g a) = .single g (Cyc.aug R q a) :=
    ⟨MonoidAlgebra.mapRingHom _ (Cyc.aug R q).toRingHom, by simp⟩
  have e₂ (x) : Φ (θ (part S x)) = univ R τ' (part S x) := by rw [hθ, hΦ]; exact congrArg (MonoidAlgebra.single _) (au _ _)
  have re := RankOneChains.isRed X ok e₀
  have re' := RankOneChains.isRed X ok' e₀'
  have re₂ := RankOneChains.isRed X okθ e₁
  have cyA : IsCyc (Cyc R q) q := ⟨p, Fact.out, by rw [← map_natCast (algebraMap R (Cyc R q)), ch, map_zero], pow⟩
  obtain ⟨F, bF⟩ := re₂.exists_isIteratedBockstein cyA k'
  have hF := re₂.isHom_of_isIteratedBockstein cyA bF
  have sq : ∀ x, RankOneChains.chg X S (univ R τ') (Cyc.aug R q).toRingHom 1 (RankOneChains.chg X S θ Φ (univ R τ') x) =
      RankOneChains.chg X S (univ R τ) (Cyc.aug R q).toRingHom 1 (RankOneChains.chg X S θ (Cyc.aug (Cyc R q) q).toRingHom (univ R τ) x) := by
    refine RankOneChains.gen_ind X okθ (fun a c s => ?_) fun x y hx hy => by simp only [map_add, hx, hy]
    simp only [LinearMap.map_smulₛₗ, RankOneChains.chg_gen X okθ e₁, RankOneChains.chg_gen X okθ e₂, RankOneChains.chg_gen X ok e₀, RankOneChains.chg_gen X ok' e₀']
    congr 1
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | single g a => simp [hΦ, Cyc.aug]
  obtain ⟨H, dH, eH⟩ := re₂.bockstein_naturality cyA re' bF b' (φ := (Cyc.aug R q).toRingHom) hΦ (RankOneChains.isHom_chg X okθ e₂) sq
  simp only [Int.negOnePow_zero, Units.val_one, one_pow, one_smul] at eH
  have := re.proj
  obtain ⟨l, ll, le⟩ := (DerivedInvariants.lin_red re).lift re.up re.up re.down (.id _) (f := H) (DerivedInvariants.Lin.of H dH) fun x => (re.surj (H x)).imp fun _ => Eq.symm
  have L : DerivedInvariants.Lin (RingHom.id (Cyc R q)) (-(k' : ℤ)) fun x => F x - (d (l x) + l (d x)) :=
    (DerivedInvariants.Lin.of F hF.deg).sub ((ll.left re.up).plus (ll.right re.up))
  have hL : IsHom (-(k' : ℤ)) L.map := ⟨L.deg, fun x => by
    change d (F x - (d (l x) + l (d x))) = F (d x) - (d (l (d x)) + l (d (d x)))
    rw [map_sub, map_add, hF.comm, re.up.dd, re.up.dd, ll.zero, zero_add, add_zero]⟩
  have eq (x) : RankOneChains.chg X S (univ R τ) (Cyc.aug R q).toRingHom 1 (L.map x) = κ' (RankOneChains.chg X S (univ R τ) (Cyc.aug R q).toRingHom 1 x) := by
    change RankOneChains.chg X S (univ R τ) (Cyc.aug R q).toRingHom 1 (F x - (d (l x) + l (d x))) = _
    rw [map_sub, map_add, ← re.hom.comm, ← le, ← le, ← eH, sub_sub_cancel]
  obtain ⟨h, -, e⟩ := re.bockstein_naturality cy re b b (φ := .id R) (Φ := .id _) (fun _ _ => rfl) hL eq
  exact ⟨h, e⟩

end ArtinAllFieldsProofs.RankOneCapCommutation
