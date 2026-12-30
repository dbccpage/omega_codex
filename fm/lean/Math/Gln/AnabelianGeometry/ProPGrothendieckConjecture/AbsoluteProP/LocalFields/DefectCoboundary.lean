import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CharacterExtensionCore
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Centre

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem le_map_fst_of_isCongruentPairSubgroup (l1 : L1) (l4 : L4) (bu : BU) {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) {H} (h : IsCongruentPairSubgroup G H) : G ≤ H.map (.fst (G0 p) (G0 p)) := by
  obtain ⟨-, cW⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  have cP := (G.isClosed_of_isOpen hG).inter cW
  have k : ∀ g ∈ G, ∃ s ∈ H.map (.fst (G0 p) (G0 p)), s * g⁻¹ ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) := fun g m => by
    rw [← h.2.1] at m
    obtain ⟨x, a, rfl⟩ := m
    exact ⟨x.1, ⟨x, a, rfl⟩, (h.2.2 x a).1⟩
  have := (bu p _ (G ⊓ WildInertia₂ p) cP).2.2.2.2.2.1 (eq_bot_iff.2 (l4 p ▸ ((bu p _ _ cW).2.2.2.2.1 _ inf_le_right).1)) (H.map (.fst (G0 p) (G0 p)) ⊓ (G ⊓ WildInertia₂ p)) inf_le_right
    ((h.1.isCompact.image continuous_fst).isClosed.inter cP) (le_antisymm (sup_le inf_le_right (f3_le _ _)) fun g m => by
      obtain ⟨s, a, b⟩ := k g m.1
      have := Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.inv_mem _ b)) (Subgroup.mem_sup_left (S := H.map (.fst (G0 p) (G0 p)) ⊓ (G ⊓ WildInertia₂ p)) ⟨a, by simpa using Subgroup.mul_mem _ (f3_le _ _ b) m⟩)
      simpa using this)
  intro g m
  obtain ⟨s, a, b⟩ := k g m
  simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ (inf_eq_right.1 this (f3_le _ _ b))) a
theorem exists_aut_of_defect_coboundary (l1 : L1) (l4 : L4) (bu : BU) (lf : LF) {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) {E : Type} [Group E] [TopologicalSpace E] [Pf E] {N : Subgroup G} [nN : N.Normal] (cN : IsClosed (N : Set G))
    (hN : ∀ n ∈ N, n.1 ∈ WildInertia₂ p ∧ n.1 ∈ CyclotomicCharacterKernel p) (π π' : G →* E) (c : Continuous π) (c₁ : Continuous π') (σ : N.map π →* G) (c' : Continuous σ) (hσ : ∀ u, σ u ∈ N ∧ π (σ u) = u) (T : Subgroup G)
    (hT : T = N ⊓ π.ker ⊓ (CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G) (d : G → N.map π) (hd : ∀ g, (d g).1 = π' g * (π g)⁻¹ ∧ (d g).1 ∈ CharacterKernelMod p (N.map π))
    (hb : ∀ f : G → (Qb p)ˣ, IsEquivariantCharacterOn T f → ∃ b : G → (Qb p)ˣ, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x * x • b y * f (o3_D π σ x (d y))) : ∃ β : G ≃ₜ* G, ∀ g, π (β g) = π' g ∧ β g * g⁻¹ ∈ N := by
  classical
  obtain ⟨nT, nK, cK, s1, tr⟩ := o3_core l1 l4 bu o1_holds hG cN hN π c σ c' hσ T hT
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  let U := N ⊓ (CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G
  have nU : U.Normal := inferInstance
  let H₀ : Subgroup (G × G) := { carrier := {x | π x.1 = π' x.2 ∧ x.1 * x.2⁻¹ ∈ U}
                                 one_mem' := by simp
                                 mul_mem' := fun {x y} a b => ⟨by simp [a.1, b.1], by simpa [mul_assoc] using U.mul_mem a.2 (nU.conj_mem _ b.2 x.2)⟩
                                 inv_mem' := fun {x} a => ⟨by simp [a.1], by simpa [mul_assoc] using nU.conj_mem _ (U.inv_mem a.2) x.1⁻¹⟩ }
  have cH : IsClosed (H₀ : Set (G × G)) := (isClosed_eq (by fun_prop) (by fun_prop)).inter ((cN.inter (cK.preimage continuous_subtype_val)).preimage (f := fun x : G × G => x.1 * x.2⁻¹) (by fun_prop))
  let ι := G.subtype.prodMap G.subtype
  have cι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  have mH : ∀ x : G × G, ι x ∈ H₀.map ι ↔ x ∈ H₀ := fun x => Subgroup.mem_map_iff_mem (Subtype.val_injective.prodMap Subtype.val_injective)
  have hy : IsCongruentPairSubgroup G (H₀.map ι) := ⟨(cH.isCompact.image cι).isClosed, le_antisymm (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact x.2.2) fun g m =>
    ⟨_, ⟨(σ (d ⟨g, m⟩) * ⟨g, m⟩, ⟨g, m⟩), ⟨by simp [(hσ _).2, (hd _).1], by simpa [U] using (⟨(hσ _).1, (s1 _ (hd _).2).1⟩ : σ (d ⟨g, m⟩) ∈ U)⟩, rfl⟩, rfl⟩, by
      rintro _ ⟨x, a, rfl⟩; exact ⟨a.2.2, (hN _ a.2.1).2⟩⟩
  suffices h : Gd ((MonoidHom.snd _ _).comp (H₀.map ι).subtype) by
    obtain ⟨β, h⟩ := lf p G hG _ ⟨hy, h⟩
    exact ⟨β, fun g => ⟨((mH (β g, g)).1 (h g)).1, ((mH (β g, g)).1 (h g)).2.1⟩⟩
  intro f cf ef
  have mT : ∀ t, t ∈ T ↔ (t, 1) ∈ H₀ := fun t => by
    rw [hT]; exact ⟨fun a => ⟨a.1.2.trans (map_one _).symm, by simpa [U] using (⟨a.1.1, a.2⟩ : t ∈ U)⟩, fun a => by
      have : t ∈ U := by simpa using a.2
      exact ⟨⟨this.1, a.1.trans (map_one _)⟩, this.2⟩⟩
  let k : T →* ((MonoidHom.snd _ _).comp (H₀.map ι).subtype).ker := MonoidHom.mk' (fun t => ⟨⟨ι (t, 1), (mH _).2 ((mT _).1 t.2)⟩, rfl⟩) fun a b => by ext <;> simp [ι]
  have ck : Continuous k := ((cι.comp (by fun_prop)).subtype_mk _).subtype_mk _
  have cT : IsClosed (T : Set G) := hT ▸ (cN.inter (isClosed_singleton.preimage c)).inter (cK.preimage continuous_subtype_val)
  have oT : ProPResidual₃ p T = ⊥ := by
    have := ((bu p G T cT).2.2.2.2.2.2 _ G.subtype continuous_subtype_val).1
    refine (Subgroup.map_eq_bot_iff_of_injective _ G.subtype_injective).1 (eq_bot_iff.2 (this ▸ l4 p ▸ ((bu p _ _ ((l1 p).2.2.2.2 (WildInertia₂ p) (by simp)).2).2.2.2.2.1 _ ?_).1))
    rintro _ ⟨t, h, rfl⟩
    exact (hN t (hT ▸ h :).1.1).1
  obtain ⟨n, hn⟩ := o3_tor cT.isCompact oT (f.comp k) (cf.comp_continuous ck)
  let F : G → (Qb p)ˣ := fun t => if h : t ∈ T then f (k ⟨t, h⟩) else 1
  have eF : ∀ t (h : t ∈ T), F t = f (k ⟨t, h⟩) := fun t h => dif_pos h
  have hF : IsEquivariantCharacterOn T F := ⟨by simp only [eF _ (Subtype.property _)]; exact cf.comp_continuous ck, fun x h => ⟨fun y m => by rw [eF _ h, eF _ m, eF _ (T.mul_mem h m), ← map_mul, ← map_mul]; rfl, fun g => by
    obtain ⟨_, ⟨z, a, rfl⟩, e⟩ := le_map_fst_of_isCongruentPairSubgroup l1 l4 bu hG hy g.2
    obtain rfl : z.1 = g := Subtype.ext e
    rw [eF _ h, eF _ (nT.conj_mem _ h _), ef ⟨ι z, z, a, rfl⟩ (k ⟨x, h⟩) _ (by ext <;> simp [k, ι])]
    have := smul_eq_of_mem_cyclotomicCharacterKernel (hN _ a.2.1).2 (z := z.2 • f (k ⟨x, h⟩)) (n := n) (by rw [← smul_pow']; exact (congrArg _ (hn ⟨x, h⟩)).trans (smul_one _))
    exact this.symm.trans (show (z.1 * z.2⁻¹) • z.2 • f (k ⟨x, h⟩) = _ by rw [mul_smul, inv_smul_smul])⟩⟩
  obtain ⟨b, cb, hb⟩ := hb F hF
  let t : G × G → G := fun x => x.1 * x.2⁻¹ * (σ (d x.2))⁻¹
  have tT : ∀ x ∈ H₀, t x ∈ T := fun x a => hT ▸ ⟨⟨N.mul_mem a.2.1 (N.inv_mem (hσ _).1), by simp [t, (hσ _).2, (hd _).1, a.1]⟩, Subgroup.mul_mem _ a.2.2 (Subgroup.inv_mem _ (s1 _ (hd _).2).1)⟩
  have cd : Continuous d := continuous_induced_rng.2 (by simpa only [Function.comp_def, (hd _).1] using by fun_prop)
  have d1 : d 1 = 1 := Subtype.ext (by simp [(hd _).1])
  let r : H₀.map ι → G × G := fun x => (⟨x.1.1, let ⟨y, _, e⟩ := x.2; e ▸ y.1.2⟩, ⟨x.1.2, let ⟨y, _, e⟩ := x.2; e ▸ y.2.2⟩)
  have rH : ∀ x, r x ∈ H₀ := fun x => (mH _).1 x.2
  have cr : Continuous r := by fun_prop
  refine ⟨fun x => F (t (r x)) / b (r x).2, ⟨(o3_lc hF (by fun_prop) fun x => tT _ (rH x)).div (cb.comp_continuous (by fun_prop)), fun x y => ?_⟩, fun x => ?_⟩
  · have e : d ((r x).2 * (r y).2) = d (r x).2 * conjOnImage π (r x).2 (d (r y).2) := Subtype.ext (by simp [(hd _).1, conjOnImage, mul_assoc])
    have e' : t (r (x * y)) = t (r x) * (σ (d (r x).2) * ((r x).2 * t (r y) * (r x).2⁻¹ * o3_D π σ (r x).2 (d (r y).2)) * (σ (d (r x).2))⁻¹) := by
      rw [show r (x * y) = r x * r y from rfl]; simp only [t, o3_D, Prod.fst_mul, Prod.snd_mul, e, map_mul]; group
    have m1 := nT.conj_mem _ (tT _ (rH y)) (r x).2
    have m2 := (s1 _ (hd (r y).2).2).2 (r x).2
    obtain ⟨n, t1, -⟩ := tr F hF
    have fx : ∀ u, ∀ t ∈ T, σ u • F t = F t := fun u t h => smul_eq_of_mem_cyclotomicCharacterKernel (hN _ (hσ u).1).2 (t1 t h).1
    change F _ / b ((r x).2 * (r y).2) = _ * (r x).2 • (F (t (r y)) / b (r y).2)
    rw [e', (hF.2 _ (tT _ (rH x))).1 _ (nT.conj_mem _ (T.mul_mem m1 m2) _), (hF.2 _ (T.mul_mem m1 m2)).2, fx _ _ (T.mul_mem m1 m2), (hF.2 _ m1).1 _ m2, (hF.2 _ (tT _ (rH y))).2, hb, smul_div',
      ← mul_assoc, mul_div_mul_right_eq_div, div_mul_div_comm]
  · have e : (r x).2 = 1 := Subtype.ext x.2
    have b1 : b 1 = 1 := by simpa [d1, o3_D, o3_one hF] using hb 1 1
    change F _ / b _ = _
    rw [e, b1, div_one, eF _ (tT _ (rH x))]
    refine congrArg f (Subtype.ext (Subtype.ext (Prod.ext ?_ x.2.symm)))
    change (t (r x)).1 = _
    simp only [t, e, d1, map_one, inv_one, mul_one]
    rfl
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
