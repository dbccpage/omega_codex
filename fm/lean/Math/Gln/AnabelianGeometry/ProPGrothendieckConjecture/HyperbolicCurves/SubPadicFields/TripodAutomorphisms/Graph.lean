import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
variable {G Q : Type} [Group G] [Group Q] {Γ : Subgroup G} [Γ.Normal] {h : Γ →* Q}
theorem exists_mulAut_action_conjNormal (hs : Function.Surjective h) (n : (h.ker.map Γ.subtype).Normal) : ∃ κ : G →* MulAut Q, ∀ s u, κ s (h u) = h (MulAut.conjNormal s u) := by
  have k : ∀ s : G, h.ker ≤ (h.comp (MulAut.conjNormal (H := Γ) s).toMonoidHom).ker := fun s u m => by
    obtain ⟨v, a, b⟩ := n.conj_mem _ ⟨u, m, rfl⟩ s
    exact (congrArg h (Subtype.ext b.symm)).trans a
  choose f hf using fun s : G => show ∃ f : Q →* Q, ∀ u, f (h u) = h (MulAut.conjNormal s u) from
    ⟨h.liftOfRightInverse _ (Function.rightInverse_surjInv hs) ⟨_, k s⟩, h.liftOfRightInverse_comp_apply _ _ _⟩
  have i : ∀ s t : G, s * t = 1 → (f s).comp (f t) = .id Q := fun s t e => MonoidHom.ext (hs.forall.2 fun u => by
    rw [MonoidHom.comp_apply, hf, hf, ← MulAut.mul_apply, ← map_mul, e, map_one]; rfl)
  refine ⟨.mk' (fun s => (f s).toMulEquiv (f s⁻¹) (i _ _ (by simp)) (i _ _ (by simp))) fun s t => MulEquiv.ext (hs.forall.2 fun u => ?_), hf⟩
  show f _ _ = f s (f t _)
  rw [hf, hf, hf, map_mul]; rfl
variable (Γ) in
def conjugationGraphRel (κ : G →* MulAut Q) (z : MulAut Q) (s t : G) : Prop := t * s⁻¹ ∈ Γ ∧ z * κ s = κ t * z
def n6H (κ : G →* MulAut Q) (z : MulAut Q) : Prop := ∀ s, z * κ s * z⁻¹ * (κ s)⁻¹ ∈ MulAut.conj.range
variable {κ : G →* MulAut Q} {z z' : MulAut Q} {s t r s' t' : G}
omit [Γ.Normal] in
theorem conjugationGraphRel_symm (a : conjugationGraphRel Γ κ z s t) : conjugationGraphRel Γ κ z⁻¹ t s := ⟨by simpa using inv_mem a.1, by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, a.2, mul_inv_cancel_right]⟩
omit [Γ.Normal] in
theorem conjugationGraphRel_trans (a : conjugationGraphRel Γ κ z s r) (b : conjugationGraphRel Γ κ z' r t) : conjugationGraphRel Γ κ (z' * z) s t := ⟨by simpa using mul_mem b.1 a.1, by rw [mul_assoc, a.2, ← mul_assoc, b.2, mul_assoc]⟩
theorem conjugationGraphRel_mul (a : conjugationGraphRel Γ κ z s t) (b : conjugationGraphRel Γ κ z s' t') : conjugationGraphRel Γ κ z (s * s') (t * t') :=
  ⟨by simpa [mul_assoc] using mul_mem (‹Γ.Normal›.conj_mem _ b.1 t) a.1, by rw [map_mul, map_mul, ← mul_assoc, a.2, mul_assoc, b.2, mul_assoc]⟩
theorem n6_inv (H : n6H κ z) : n6H κ z⁻¹ := fun s => by
  obtain ⟨q, e⟩ := H s
  refine ⟨z⁻¹ q⁻¹, ?_⟩
  rw [show z⁻¹ * κ s * z⁻¹⁻¹ * (κ s)⁻¹ = z⁻¹ * (z * κ s * z⁻¹ * (κ s)⁻¹)⁻¹ * z by group, ← e]
  ext y
  simp
variable (hs : Function.Surjective h) (hκ : ∀ s u, κ s (h u) = h (MulAut.conjNormal s u))
include hs hκ
theorem action_eq_conj_of_mem₂ (u : Γ) : κ u = MulAut.conj (h u) := MulEquiv.ext (hs.forall.2 fun v => by
  rw [hκ, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; rfl)
theorem exists_conjugationGraphRel (H : n6H κ z) (s : G) : ∃ t, conjugationGraphRel Γ κ z s t := by
  obtain ⟨q, e⟩ := H s
  obtain ⟨u, rfl⟩ := hs q
  exact ⟨u * s, by simp, by rw [map_mul, action_eq_conj_of_mem₂ hs hκ, e]; group⟩
variable (ce : Function.Injective (MulAut.conj : Q →* _))
include ce
theorem conjugationGraphRel_iff_apply_eq {u v : Γ} : conjugationGraphRel Γ κ z u v ↔ z (h u) = h v := by
  rw [conjugationGraphRel, action_eq_conj_of_mem₂ hs hκ, action_eq_conj_of_mem₂ hs hκ, and_iff_right (mul_mem v.2 (inv_mem u.2)), show z * MulAut.conj (h u) = MulAut.conj (z (h u)) * z by ext; simp, mul_left_inj, ce.eq_iff]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TopologicalSpace Q] [T2Space Q] [(h.ker.map Γ.subtype).Normal]
theorem exists_hom_graph_eq_conjugationGraphRel (cl : IsClosed (Γ : Set G)) (hc : Continuous h) (zc : Continuous z) (H : n6H κ z) :
    ∃ φ : G →* G ⧸ h.ker.map Γ.subtype, Continuous φ ∧ Function.Surjective φ ∧ ∀ s t : G, φ s = t ↔ conjugationGraphRel Γ κ z s t := by
  have U : ∀ {s t t' : G}, conjugationGraphRel Γ κ z s t → ((t : G ⧸ h.ker.map Γ.subtype) = t' ↔ conjugationGraphRel Γ κ z s t') := fun {s t t'} a => by
    rw [QuotientGroup.eq]
    refine ⟨fun ⟨u, m, e⟩ => ?_, fun b => ?_⟩
    · have := conjugationGraphRel_mul a ((conjugationGraphRel_iff_apply_eq hs hκ ce (u := 1) (v := u)).2 (by rw [map_one, map_one]; exact m.symm))
      rwa [show u.1 = _ from e, mul_inv_cancel_left, OneMemClass.coe_one, mul_one] at this
    · have c := conjugationGraphRel_trans (conjugationGraphRel_symm a) b
      have m : t⁻¹ * t' ∈ Γ := ‹Γ.Normal›.mem_comm c.1
      refine ⟨⟨_, m⟩, ce ?_, rfl⟩
      rw [← action_eq_conj_of_mem₂ hs hκ, map_mul, map_inv, map_one, inv_mul_eq_one]
      simpa using c.2
  choose τ hτ using exists_conjugationGraphRel hs hκ H
  choose σ hσ using fun u => hs (z (h u))
  have cj : ∀ u : Γ, Continuous fun s : G => h (MulAut.conjNormal s u) := fun u => hc.comp (((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _)
  have C : IsClosed {x : G × G | conjugationGraphRel Γ κ z x.1 x.2} := by
    refine (cl.preimage (f := fun x : G × G => x.2 * x.1⁻¹) (by fun_prop)).inter ?_
    show IsClosed {x : G × G | z * κ x.1 = κ x.2 * z}
    simp only [MulEquiv.ext_iff, hs.forall, MulAut.mul_apply, Set.ofPred_forall]
    refine isClosed_iInter fun u => ?_
    simp only [← hσ u, hκ]
    exact isClosed_eq (zc.comp ((cj u).comp continuous_fst)) ((cj _).comp continuous_snd)
  refine ⟨.mk' (fun s => τ s) fun s t => (U (hτ _)).2 (conjugationGraphRel_mul (hτ s) (hτ t)), continuous_iff_isClosed.2 fun F f => ?_, QuotientGroup.mk_surjective.forall.2 fun t => ?_, fun s t => U (hτ s)⟩
  · convert ((C.inter (f.preimage (QuotientGroup.continuous_mk.comp continuous_snd))).isCompact.image continuous_fst).isClosed using 1
    refine Set.ext fun s => ⟨fun m => ⟨(s, τ s), ⟨hτ s, m⟩, rfl⟩, ?_⟩
    rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (s := F) ((U (hτ _)).2 a) b
  · obtain ⟨s, a⟩ := exists_conjugationGraphRel hs hκ (n6_inv H) t
    exact ⟨s, (U (hτ s)).2 (conjugationGraphRel_symm a)⟩
end ProPGrothendieck.HyperbolicCurves
