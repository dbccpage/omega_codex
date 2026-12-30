import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.TameKernelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.DefectCoboundary

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_aut_graph_mem_of_extension (l1 : L1) (l4 : L4) (bu : BU) (lf : LF) {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) (H₀ : Subgroup (G × G)) (cH : IsClosed (H₀ : Set (G × G))) (on : ∀ g, ∃ h, (h, g) ∈ H₀)
    (nr : ∀ x ∈ H₀, (x.1 * x.2⁻¹).1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ⊓ CyclotomicCharacterKernel p) (T U : Subgroup G) (nT : T.Normal) (nU : U.Normal) (mT : ∀ t, t ∈ T ↔ (t, 1) ∈ H₀) (mU : ∀ x ∈ H₀, x.1 * x.2⁻¹ ∈ U)
    (hb : ∀ f : G → (Qb p)ˣ, IsEquivariantCharacterOn T f → ∃ F, IsEquivariantCharacterOn U F ∧ Set.EqOn F f T) : ∃ β : G ≃ₜ* G, ∀ g, (β g, g) ∈ H₀ := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  let ι := G.subtype.prodMap G.subtype
  have cι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  have mH : ∀ x : G × G, ι x ∈ H₀.map ι ↔ x ∈ H₀ := fun x => Subgroup.mem_map_iff_mem (Subtype.val_injective.prodMap Subtype.val_injective)
  have hy : IsCongruentPairSubgroup G (H₀.map ι) := ⟨(cH.isCompact.image cι).isClosed, le_antisymm (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact x.2.2) fun g m =>
    let ⟨h, a⟩ := on ⟨g, m⟩; ⟨_, ⟨_, a, rfl⟩, rfl⟩, by rintro _ ⟨x, a, rfl⟩; exact nr x a⟩
  suffices h : Gd ((MonoidHom.snd _ _).comp (H₀.map ι).subtype) by
    obtain ⟨β, h⟩ := lf p G hG _ ⟨hy, h⟩
    exact ⟨β, fun g => (mH (β g, g)).1 (h g)⟩
  intro f cf ef
  let k : T →* ((MonoidHom.snd _ _).comp (H₀.map ι).subtype).ker := MonoidHom.mk' (fun t => ⟨⟨ι (t, 1), (mH _).2 ((mT _).1 t.2)⟩, rfl⟩) fun a b => by ext <;> simp [ι]
  have ck : Continuous k := ((cι.comp (by fun_prop)).subtype_mk _).subtype_mk _
  have cT : IsClosed (T : Set G) := Set.ext mT ▸ cH.preimage (f := fun t : G => (t, (1 : G))) (by fun_prop)
  have oT : ProPResidual₃ p T = ⊥ := by
    have := ((bu p G T cT).2.2.2.2.2.2 _ G.subtype continuous_subtype_val).1
    refine (Subgroup.map_eq_bot_iff_of_injective _ G.subtype_injective).1 (eq_bot_iff.2 (this ▸ l4 p ▸ ((bu p _ _ ((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).2).2.2.2.2.1 _ ?_).1))
    rintro _ ⟨t, h, rfl⟩
    simpa using (f3_le _ _ (nr _ ((mT t).1 h)).1).2
  obtain ⟨n, hn⟩ := o3_tor cT.isCompact oT (f.comp k) (cf.comp_continuous ck)
  let F : G → (Qb p)ˣ := fun t => if h : t ∈ T then f (k ⟨t, h⟩) else 1
  have eF : ∀ t (h : t ∈ T), F t = f (k ⟨t, h⟩) := fun t h => dif_pos h
  have hF : IsEquivariantCharacterOn T F := ⟨by simp only [eF _ (Subtype.property _)]; exact cf.comp_continuous ck, fun x h => ⟨fun y m => by rw [eF _ h, eF _ m, eF _ (T.mul_mem h m), ← map_mul, ← map_mul]; rfl, fun g => by
    obtain ⟨_, ⟨z, a, rfl⟩, e⟩ := le_map_fst_of_isCongruentPairSubgroup l1 l4 bu hG hy g.2
    obtain rfl : z.1 = g := Subtype.ext e
    rw [eF _ h, eF _ (nT.conj_mem _ h _), ef ⟨ι z, z, a, rfl⟩ (k ⟨x, h⟩) _ (by ext <;> simp [k, ι])]
    have := smul_eq_of_mem_cyclotomicCharacterKernel (nr _ a).2 (z := z.2 • f (k ⟨x, h⟩)) (n := n) (by rw [← smul_pow']; exact (congrArg _ (hn ⟨x, h⟩)).trans (smul_one _))
    exact this.symm.trans (show (z.1 * z.2⁻¹) • z.2 • f (k ⟨x, h⟩) = _ by rw [mul_smul, inv_smul_smul])⟩⟩
  obtain ⟨B, hB, eB⟩ := hb F hF
  let r : H₀.map ι → G × G := fun x => (⟨x.1.1, let ⟨y, _, e⟩ := x.2; e ▸ y.1.2⟩, ⟨x.1.2, let ⟨y, _, e⟩ := x.2; e ▸ y.2.2⟩)
  have rH : ∀ x, r x ∈ H₀ := fun x => (mH _).1 x.2
  have cr : Continuous r := by fun_prop
  refine ⟨fun x => B ((r x).1 * (r x).2⁻¹), ⟨o3_lc hB (by fun_prop) fun x => mU _ (rH x), fun x y => ?_⟩, fun x => ?_⟩
  · change B ((r x).1 * (r y).1 * ((r x).2 * (r y).2)⁻¹) = _ * (r x).2 • B _
    rw [← (hB.2 _ (mU _ (rH y))).2, ← (hB.2 _ (mU _ (rH x))).1 _ (nU.conj_mem _ (mU _ (rH y)) _)]
    congr 1; group
  · have e : (r x).2 = 1 := Subtype.ext x.2
    have m : (r x).1 ∈ T := (mT _).2 (e ▸ rH x)
    change B _ = _
    rw [e, inv_one, mul_one, eB m, eF _ m]
    exact congrArg f (Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm)))
theorem s4_of (l1 : L1) (l4 : L4) (bu : BU) (_ : TM) (s3 : S3) (lf : LF) : S4 := by
  intro p hp G hG U hU oU nU l _ θ κ w hl hd lθ hw tw h hκ
  obtain ⟨e, he, s3⟩ := s3 p G hG U hU oU nU l θ κ w hl hd lθ hw tw h
  obtain ⟨-, nN, -, cN, kW, tN, -, -, M, hM, -, sM⟩ := exists_closed_lattice_stable_twisted_shift l1 l4 bu hG hU oU nU hl hd lθ h _ rfl
  have hN : ∀ n ∈ (WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G, n.1 ∈ WildInertia₂ p ∧ n.1 ∈ CyclotomicCharacterKernel p := fun n m => ⟨m.1, kW m.2⟩
  generalize (WildInertia₂ p ⊓ ProPResidual₃ p U).subgroupOf G = N at *
  obtain ⟨nI, cI⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  obtain ⟨cK, nK⟩ := (bu p _ (G ⊓ WildInertia₂ p) ((G.isClosed_of_isOpen hG).inter cI)).1 p
  have nK : ((CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G).Normal := ⟨fun x h g => (Subgroup.mem_normalizer_iff.1 (nK (Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer g.2, by simp [Subgroup.normalizer_eq_top]⟩)) _).1 h⟩
  let V := N ⊓ (CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G
  have nV : V.Normal := inferInstance
  have ad := fun x (m : x ∈ N) => s2_add h (hN x m).2 (tN m)
  let k : N →* Multiplicative (ZMod l → ℤ_[p]) := MonoidHom.mk' (fun x => ofAdd (κ x)) fun x y => ad x x.2 y
  have cj := fun g x (m : x ∈ N) => cocycle_conj_eq_cyclotomicCharacter_mul h g x (hN _ (nN.conj_mem x m g)).2 (tN m)
  have mM : ∀ (j : ℤ_[p]) g, ∃ n ∈ N, ∀ c, κ n c = j * κ g (c - 1) := fun j g => by
    obtain ⟨n, m, a⟩ := hκ g
    obtain ⟨n', m', a'⟩ := hM.le (M.smul_mem j (sM w _ (hM.ge ⟨n, m, a.symm⟩)))
    exact ⟨n', m', fun c => by simpa [mem_cyclotomicCharacterKernel_iff.1 (kW hw), tw] using congrFun a' c⟩
  refine ⟨e, fun j => ?_⟩
  have ac : ∀ x y : G, x * y⁻¹ ∈ N → ch x.1 = ch y.1 ∧ θ x = θ y := fun x y m =>
    ⟨by simpa [mem_cyclotomicCharacterKernel_iff.1 (show x.1 * y.1⁻¹ ∈ _ from (hN _ m).2)] using s2_mul (x.1 * y.1⁻¹) y.1, by simpa [mul_inv_eq_one] using tN m⟩
  let H₀ : Subgroup (G × G) := {
    carrier := {x | x.1 * x.2⁻¹ ∈ V ∧ ∀ c, κ x.1 c = κ x.2 c + p ^ e * j * κ x.2 (c - 1)}
    one_mem' := by simp [s2_one h]
    mul_mem' := fun {x y} a b => ⟨by simpa [mul_assoc] using V.mul_mem a.1 (nV.conj_mem _ b.1 x.2), fun c => by
      simp only [Prod.fst_mul, Prod.snd_mul, h.2.2.1, a.2, b.2, ac _ _ a.1.1, sub_right_comm c 1]; ring⟩
    inv_mem' := fun {x} a => have m : x.1⁻¹ * x.2⁻¹⁻¹ ∈ V := by simpa [mul_assoc] using nV.conj_mem _ (V.inv_mem a.1) x.1⁻¹
      ⟨m, fun c => by
        have i := fun (g : G) c => eq_neg_of_add_eq_zero_left ((h.2.2.1 g⁻¹ g c).symm.trans (by rw [inv_mul_cancel, s2_one h]; rfl))
        simp only [Prod.fst_inv, Prod.snd_inv, i, a.2, ac _ _ m.1, sub_right_comm c 1]; ring⟩ }
  let U' := V ⊓ (((k.range).map (powMonoidHom (p ^ e))).comap k).map N.subtype
  have mU : ∀ u, u ∈ U' ↔ u ∈ N ∧ u.1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ∧ ∃ n ∈ N, κ u = p ^ e • κ n := fun u => ⟨by
    rintro ⟨a, x, ⟨_, ⟨n, rfl⟩, b⟩, rfl⟩; exact ⟨a.1, a.2, n, n.2, b.symm⟩, fun ⟨a, b, n, m, c⟩ => ⟨⟨a, b⟩, ⟨u, a⟩, ⟨_, ⟨⟨n, m⟩, rfl⟩, c.symm⟩, rfl⟩⟩
  have mT : ∀ t, t ∈ H₀.comap (.inl G G) ↔ t ∈ V ∧ κ t = 0 := fun t => by simp [H₀, s2_one h, funext_iff]
  refine (exists_aut_graph_mem_of_extension l1 l4 bu lf hG H₀ (((cN.inter (cK.preimage continuous_subtype_val)).preimage (f := fun x : G × G => x.1 * x.2⁻¹) (by fun_prop)).inter
      (by have := h.1; have := isClosed_eq (f := fun x : G × G => κ x.1) (g := fun x c => κ x.2 c + p ^ e * j * κ x.2 (c - 1)) (by fun_prop) (by fun_prop); simp only [funext_iff] at this; exact this)) (fun g => ?_) (fun x a => ⟨a.1.2, (hN _ a.1.1).2⟩) (H₀.comap (.inl G G)) U'
    ⟨fun t a g => (mT _).2 ⟨nV.conj_mem _ ((mT t).1 a).1 g, funext fun c => by simp [cj g t ((mT t).1 a).1.1, ((mT t).1 a).2]⟩⟩
    ⟨fun u a g => let ⟨a, b, n, m, c⟩ := (mU u).1 a; (mU _).2 ⟨nN.conj_mem _ a g, nK.conj_mem _ b g, _, nN.conj_mem _ m g, funext fun i => by simp [cj g _ a, cj g _ m, c, mul_left_comm]⟩⟩ (fun _ => Iff.rfl)
    (fun x a => ?_) fun f => s3 _ _ f mU fun t => (mT t).trans ⟨fun a => ⟨(mU t).2 ⟨a.1.1, a.1.2, 1, N.one_mem, by simp [a.2, s2_one h]⟩, a.2⟩, fun a => ⟨a.1.1, a.2⟩⟩).imp fun β hβ g => ⟨(hβ g).1.1, (hβ g).2⟩
  · obtain ⟨n, m, a⟩ := mM j g
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    refine ⟨n ^ p ^ (e + 1) * g, ?_, fun c => ?_⟩
    · simp only [mul_inv_cancel_right]
      exact ⟨pow_mem m _, pow_succ p e ▸ pow_mul n _ p ▸ (pow_and_commutator_mem_characterKernelMod (H := G ⊓ WildInertia₂ p) ⟨(n ^ p ^ e).2, (hN _ (pow_mem m _)).1⟩).1⟩
    · have : κ (n ^ p ^ (e + 1)) = p ^ (e + 1) • κ n := map_pow k ⟨n, m⟩ _
      simp [ad _ (pow_mem m _), this, a, add_comm, mul_assoc]
  · obtain ⟨n, m, b⟩ := mM j x.2
    refine (mU _).2 ⟨a.1.1, a.1.2, n, m, funext fun c => ?_⟩
    have := congrFun (ad _ a.1.1 x.2) c
    rw [inv_mul_cancel_right, a.2] at this
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, b, Nat.cast_pow] at this ⊢
    linear_combination -this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
