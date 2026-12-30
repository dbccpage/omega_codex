import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.DerivationUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.PlaceExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.RootSystems

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem zmod_eq_of_io_eps_pow_mul_eq {n : ℕ} (G : GaussField₂ p n) (j : ℕ) {a b : ZMod (p ^ j)} {y : G.CC} (hy : y ≠ 0)
    (h : G.io (eps p j) ^ a.val * y = G.io (eps p j) ^ b.val * y) : a = b := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 : IsPrimitiveRoot (G.io (eps p j)) (p ^ j) := by
    rw [← algebraMap_epsK₂]
    exact ((isPrimitiveRoot_epsK₂ p j).map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).map_of_injective G.io.injective
  exact ZMod.val_injective _ (h1.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (mul_right_cancel₀ hy h))

theorem field_root_chain_pow_pow {C : Type} [Field C] {ρ : ℕ → C} (h : ∀ n, ρ (n + 1) ^ p = ρ n) (j : ℕ) : ρ j ^ p ^ j = ρ 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, h, ih]

theorem gHom_and_tendsto_logDeriv_at_point₂ (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hPnt : Pnt_Cut p) (T : Pre0 A)
    (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (l : X.F → ℤ_[p]) (hl : IsHom p V l)
    (f : ℕ → T.M V) (s : ℕ → T.KK) (hf : ∀ j, f j ≠ 0 ∧ s j ^ (p ^ j) = (f j : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d (s j) = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s j)
    (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) (L : Subfield G.CC) (x0 : G.CC)
    (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC)
    (hs : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (hxL : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (hEv : G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) :
    G.IsContinuousHomOnOpenSubgroup (fun σ => ![l (q σ)]) ∧ ∀ k, Tendsto (fun j => io ((dx (Qb p) (T.M V) (f j) / f j : T.M V) : T.KK) *
      D k (io T.x)) atTop (𝓝 (G.hy (fun σ => ![l (q σ)]) 0 k * G.θ k)) := by
  obtain ⟨T0, hT0, hq⟩ := hEv
  let W : Subgroup G.De :=
    { carrier := {σ | ∀ s ∈ T0, σ.1 s = s}
      mul_mem' := fun {a b} ha hb s hs => by
        show a.1 (b.1 s) = s
        rw [hb s hs, ha s hs]
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {a} ha s hs => by
        show a.1.symm s = s
        conv_lhs => rw [← ha s hs]
        exact a.1.symm_apply_apply s }
  obtain ⟨-, L', x1, F', hL', -, hW⟩ := hFld.1 n G W ⟨T0, hT0, fun σ h => h⟩
  have hle : ∀ a ∈ G.FF, a ∈ L' := fun a ha => hL'.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let j : isometricAutFixing L' → G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle a ha)⟩
  have hj : ∀ σ, q (j σ) ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q (j σ)) z) := fun σ =>
    hq (j σ) ((hW (j σ)).1 σ.2.2)
  have hM : ∀ z : T.M V, io z ∈ L' := by
    intro z
    obtain ⟨y, hy, h⟩ := axLemmaBaseField_holds (G.ext hL') (io z) 0 fun σ => by
      rw [(hj σ).2, towerAction_apply_of_mem_fixed_field (hj σ).1 _ z.2, sub_self, norm_zero]
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h ▸ hy
  have hs0 : ∀ i, io (s i) ≠ 0 := fun i h => by
    have h1 : s i = 0 := (map_eq_zero io).1 h
    have h2 := (hf i).2.1
    rw [h1, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
    exact (hf i).1 (Subtype.ext h2.symm)
  have hact : ∀ i (σ : isometricAutFixing L'), σ.1 (io (s i)) =
      G.io (eps p i) ^ (PadicInt.toZModPow i (l (q (j σ)))).val * io (s i) := fun i σ => by
    rw [(hj σ).2, (hf i).2.2 _ (hj σ).1, map_mul, map_pow, hs, algebraMap_epsK₂]
  have hHom : GaussFieldAbelConverse.Hom L' fun σ => l (q (j σ)) := by
    refine ⟨fun σ τ => ?_, fun i => ⟨{io (s i)}, fun y hy => ?_, fun σ τ h => ?_⟩⟩
    · have : q (j (σ * τ)) = q (j σ) * q (j τ) := by
        refine towerAction_faithful₃ (hj _).1.1 (T.D.mul_mem (hj _).1.1 (hj _).1.1) fun z => io.injective ?_
        rw [← (hj _).2, towerAction_mul₃ (hj _).1.1 (hj _).1.1, ← (hj σ).2, ← (hj τ).2]
        rfl
      show l _ = _
      rw [this, hl.2 _ (hj _).1.2 _ (hj _).1.2]
    · rw [Finset.mem_singleton.1 hy]
      have hp : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
      refine ⟨Polynomial.X ^ (p ^ i) - Polynomial.C (io (f i)), Polynomial.X_pow_sub_C_ne_zero hp _, fun m => ?_, ?_⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        refine L'.sub_mem ?_ ?_ <;> split_ifs
        exacts [L'.one_mem, L'.zero_mem, hM _, L'.zero_mem]
      · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← map_pow, (hf i).2.1,
          sub_self]
    · refine zmod_eq_of_io_eps_pow_mul_eq G i (hs0 i) ?_
      rw [← hact, ← hact]
      exact h _ (Finset.mem_singleton_self _)
  obtain ⟨⟨D', hD'⟩, h2⟩ := (hHy n 1 G).2.2 L' x1 F' hL'
  obtain ⟨hG, h3⟩ := h2 j (fun σ => ![l (q σ)]) (fun _ => rfl) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hHom
  refine ⟨hG, fun k => ?_⟩
  have hε : isCompatibleRootsOfUnity p fun n => G.io (eps p n) :=
    ⟨by show G.io _ = 1; rw [(isCompatibleRootsOfUnity_eps₅ p).1, map_one],
      fun h => (isCompatibleRootsOfUnity_eps₅ p).2.1 (G.io.injective (h.trans (map_one _).symm)),
      fun n => by show G.io _ ^ p = G.io _; rw [← map_pow, (isCompatibleRootsOfUnity_eps₅ p).2.2]⟩
  have hK : isKummerData (G.ext hL') (fun n => G.io (eps p n)) G.rt (fun i σ => G.κ i (j σ)) :=
    ⟨hε, fun i => ⟨(G.kum i).1, fun σ m => (G.kum i).2 (j σ) m⟩⟩
  have hAp : GaussFieldAbelConverse.Approx (G.ext hL') (fun n => G.io (eps p n)) (fun σ => l (q (j σ))) fun i => io (f i) := by
    choose ρ hρ using fun i => exists_isCompatiblePowRoots (p := p) (io (s i))
    have hf0 : ∀ i, io (f i) ≠ 0 := fun i h => (hf i).1 (Subtype.ext ((map_eq_zero io).1 h))
    have hr : ∀ i, isCompatiblePowRoots p (io (f i)) fun m => ρ i m ^ p ^ i := fun i =>
      ⟨by show ρ i 0 ^ _ = _; rw [(hρ i).1, ← map_pow, (hf i).2.1],
        fun m => by show (ρ i (m + 1) ^ _) ^ p = ρ i m ^ _; rw [← pow_mul, mul_comm, pow_mul, (hρ i).2]⟩
    choose κ hκ using fun i => exists_isKummerMap_of_isCompatiblePowRoots (G.ext hL') hε (hM (f i)) (hf0 i) (hr i)
    refine ⟨_, κ, fun i => ⟨hM _, hf0 i, hr i, hκ i, fun σ => zmod_eq_of_io_eps_pow_mul_eq G i (hs0 i) ?_⟩⟩
    have := hκ i σ i
    simp only [field_root_chain_pow_pow (hρ i).2, (hρ i).1] at this
    rw [← this]
    exact (hact i σ).symm
  have h4 := (((hEta p G.CC (G.ext hL') _ _ _ D' hK hD').1 _ hHom).2.1 _ hAp) k
  rw [h3 D' hD' 0 k]
  refine h4.congr fun i => ?_
  have hxx : io T.x ∈ L' := hM (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
  have e1 : D' k (io T.x) = D k (io T.x) :=
    (((hPnt X A T).2 n G io hs hx).2 L x0 F hL D hxL hD).2.2.1 L' x1 F' hL' D' hD' k _ hxL hxx
  have e2 : D' k (io (f i)) = io (dx (Qb p) (T.M V) (f i) : T.M V) * D' k (io T.x) :=
    derivation_along_chain_rule (k := Qb p) (io.comp (algebraMap (T.M V) T.KK)) (D' k)
      (fun a b => (hD' k).2.1 _ (hM a) _ (hM b)) (fun a b => (hD' k).2.2.1 _ (hM a) _ (hM b))
      (fun c => (hD' k).2.2.2.1 _ ((G.memIffMemRangeEmbedding _).2 ⟨_, (hs c).symm⟩)) (f i)
  show D' k (io (f i)) / io (f i) = _
  rw [e2, e1, IntermediateField.coe_div, map_div₀]
  ring

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
