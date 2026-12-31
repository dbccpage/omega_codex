import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped commutatorElement
open Subgroup
section
variable {p : ℕ} [hp : Fact p.Prime] {P G A Q : Type} [Group P] [TopologicalSpace P] [Group G] [Group A] [Group Q] {g : ℕ} {a b : Fin g → P}
omit hp in
theorem locallyConstant_hom_ext_of_isPGroup₂ [Finite Q] (s : IsProPSurfaceGroup p a b) (q : IsPGroup p Q) {t t' : P →* Q} (c : IsLocallyConstant t) (c' : IsLocallyConstant t') (h : ∀ i, t (a i) = t' (a i) ∧ t (b i) = t' (b i)) : t = t' :=
  (s.2.2 Q q (t' ∘ a) (t' ∘ b) (by rw [rel_comp_monoidHom, s.2.1, map_one])).unique ⟨c, funext fun i => (h i).1, funext fun i => (h i).2⟩ ⟨c', rfl, rfl⟩
omit hp in
theorem q4_gen [Finite Q] (s : IsProPSurfaceGroup p a b) (q : IsPGroup p Q) {t : P →* Q} (c : IsLocallyConstant t) (H : Subgroup Q) (h : ∀ i, t (a i) ∈ H ∧ t (b i) ∈ H) (y : P) : t y ∈ H := by
  obtain ⟨u, ⟨cu, ua, ub⟩, -⟩ := s.2.2 H (q.to_subgroup H) (fun i => ⟨_, (h i).1⟩) (fun i => ⟨_, (h i).2⟩) (H.subtype_injective (by
    rw [← rel_comp_monoidHom, map_one, ← map_one t, ← s.2.1, ← rel_comp_monoidHom]; rfl))
  rw [locallyConstant_hom_ext_of_isPGroup₂ s q c (t' := H.subtype.comp u) (cu.comp H.subtype) fun i => ⟨(congrArg Subtype.val (congrFun ua i)).symm, (congrArg Subtype.val (congrFun ub i)).symm⟩]
  exact (u y).2
theorem q4_act (σ : A →* MulAut G) (N : Subgroup G) [N.Normal] (st : ∀ e, ∀ z ∈ N, σ e z ∈ N) : ∃ σ' : A →* MulAut (G ⧸ N), ∀ e (z : G), σ' e z = σ e z := by
  have he : ∀ e, N.map (σ e : G →* G) = N := fun e => le_antisymm (map_le_iff_le_comap.2 (st e)) fun x hx => ⟨σ e⁻¹ x, st _ x hx, by simp⟩
  exact ⟨MonoidHom.mk' (fun e => QuotientGroup.congr _ _ (σ e) (he e)) fun e f => MulEquiv.ext fun q => q.inductionOn fun x =>
    show ((σ (e * f) x : G) : G ⧸ N) = (σ e (σ f x) : G) by rw [map_mul, MulAut.mul_apply], fun _ _ => rfl⟩
theorem q4_cs (f : MulAut G) {N : Subgroup G} (st : ∀ z ∈ N, f z ∈ N) : ∀ z ∈ ⁅(⊤ : Subgroup G), N⁆, f z ∈ ⁅(⊤ : Subgroup G), N⁆ :=
  show ⁅(⊤ : Subgroup G), N⁆ ≤ ⁅(⊤ : Subgroup G), N⁆.comap f.toMonoidHom from commutator_le.2 fun x _ y hy => by
    rw [mem_comap, map_commutatorElement]; exact commutator_mem_commutator trivial (st y hy)
variable (a b) (ρ : A →* MulAut P) (σ : A →* MulAut G) (τ : G →* Q)
def homsLiftAlong : Prop := ∀ (φ : P →* Q) (α β : Fin g → G), Function.Surjective τ → τ.ker ≤ commutator G → IsLocallyConstant φ → Function.Surjective φ → (∀ e y z, φ y = τ z → φ (ρ e y) = τ (σ e z)) →
  (∀ i, φ (a i) = τ (α i) ∧ φ (b i) = τ (β i)) → rel α β ∈ ⁅(⊤ : Subgroup G), τ.ker⁆ → ∃ ψ : P →* G, IsLocallyConstant ψ ∧ ∀ y, φ y = τ (ψ y) ∧ ∀ e, ψ (ρ e y) = σ e (ψ y)
variable {a b ρ} [Finite G] (h2 : Q2) (h3 : Q3) (s : IsProPSurfaceGroup p a b) (q : IsPGroup p G) (n : ¬ p ∣ Nat.card A) (cρ : ∀ e, Continuous (ρ e))
include h2 h3 s q n cρ
theorem q4_one (z : ⁅(⊤ : Subgroup G), ⁅(⊤ : Subgroup G), τ.ker⁆⁆ = ⊥) : homsLiftAlong a b ρ σ τ := by
  intro φ α β sτ le c sφ cm ab r
  have := Finite.of_surjective τ sτ
  have qQ := q.of_surjective τ sτ
  have : Finite A := Nat.finite_of_card_ne_zero fun e => n (e ▸ dvd_zero p)
  rw [commutator_comm] at z
  have ab' : ⁅τ.ker, τ.ker⁆ = ⊥ := eq_bot_iff.2 ((commutator_mono le le_rfl).trans (commutator_commutator_eq_bot_of_rotate z (by rwa [commutator_comm τ.ker])).le)
  obtain ⟨k, k', hk, r'⟩ := h2 G τ.ker _ g α β rfl (by rwa [commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ] at z) ab' (by
    rw [← comap_map_eq, eq_top_iff]
    intro x _
    obtain ⟨y, e⟩ := sφ (τ x)
    rw [mem_comap, ← e]
    refine q4_gen s qQ c _ (fun i => ?_) y
    exact ⟨⟨α i, subset_closure (.inl ⟨i, rfl⟩), (ab i).1.symm⟩, ⟨β i, subset_closure (.inr ⟨i, rfl⟩), (ab i).2.symm⟩⟩) r
  obtain ⟨t, ⟨ct, ta, tb⟩, -⟩ := s.2.2 G q _ _ r'
  have e : ∀ y, φ y = τ (t y) := DFunLike.congr_fun (locallyConstant_hom_ext_of_isPGroup₂ s qQ c (t' := τ.comp t) (ct.comp τ) fun i => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, show t (a i) = α i * k i from congrFun ta i, show t (b i) = β i * k' i from congrFun tb i, map_mul, map_mul, (hk i).1, (hk i).2, mul_one, mul_one]
    exact ab i)
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (q.to_subgroup τ.ker)
  obtain ⟨ψ, cψ, h⟩ := h3 P G A ρ σ τ.ker t inferInstance ab' (hj ▸ ((hp.out.coprime_iff_not_dvd).2 n).symm.pow_right j) ct fun x => ⟨cρ x,
    fun w hw => (cm x 1 w ((map_one φ).trans (Eq.symm hw))).symm.trans (by simp), fun y => by rw [MonoidHom.mem_ker, map_mul, map_inv, ← cm x y _ (e y), ← e, inv_mul_cancel]⟩
  refine ⟨ψ, cψ, fun y => ⟨(e y).trans ?_, (h y).2⟩⟩
  have := (h y).1
  rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
theorem q4_ind (h5 : Q5) (m : ℕ) : ∀ (Q : Type) [Group Q] (τ : G →* Q), τ.ker ≤ Subgroup.upperCentralSeries G m → homsLiftAlong a b ρ σ τ := by
  induction m with
  | zero => intro Q _ τ u; exact q4_one σ τ h2 h3 s q n cρ (by rw [show τ.ker = ⊥ from eq_bot_iff.2 u]; simp)
  | succ m ih =>
    intro Q _ τ u φ α β sτ le c sφ cm ab r
    have st : ∀ e, ∀ w ∈ τ.ker, σ e w ∈ τ.ker := fun x w hw => (cm x 1 w ((map_one φ).trans (Eq.symm hw))).symm.trans (by simp)
    have s1 := fun e => q4_cs (σ e) (st e)
    set L := ⁅(⊤ : Subgroup G), τ.ker⁆ with hL
    have l1 : L ≤ τ.ker := commutator_le_right _ _
    have l2 : ⁅(⊤ : Subgroup G), L⁆ ≤ L := commutator_le_right _ _
    obtain ⟨σ', hσ⟩ := q4_act σ _ fun e => q4_cs (σ e) (s1 e)
    set N := ⁅(⊤ : Subgroup G), L⁆ with hN
    have mt := map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
    obtain ⟨t, ct, h⟩ := q4_one σ' (QuotientGroup.lift N τ (l2.trans l1)) h2 h3 s (q.to_quotient N) n cρ
      (by rw [QuotientGroup.ker_lift, ← mt, ← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'])
      φ (QuotientGroup.mk' N ∘ α) (QuotientGroup.mk' N ∘ β) (fun x => (sτ x).elim fun y e => ⟨y, e⟩)
      (by rw [QuotientGroup.ker_lift, _root_.commutator_def, ← mt, ← map_commutator]; exact map_mono le) c sφ
      (fun e y z => z.inductionOn fun w k => (cm e y w k).trans (congrArg (QuotientGroup.lift N τ (l2.trans l1)) (hσ e w)).symm) ab
      (by rw [QuotientGroup.ker_lift, ← mt, ← map_commutator, rel_comp_monoidHom]; exact mem_map_of_mem _ r)
    choose o ho using QuotientGroup.mk_surjective (s := N)
    let φ' := (QuotientGroup.map N L (MonoidHom.id G) l2).comp t
    have e : ∀ y, φ' y = (o (t y) : G) := fun y => congrArg (QuotientGroup.map N L (MonoidHom.id G) l2) (ho (t y)).symm
    have e' : ∀ y, φ y = τ (o (t y)) := fun y => (h y).1.trans (congrArg (QuotientGroup.lift N τ (l2.trans l1)) (ho (t y)).symm)
    obtain ⟨ψ, cψ, k⟩ := ih (G ⧸ L) (QuotientGroup.mk' L) (by
        rw [QuotientGroup.ker_mk', hL, commutator_comm]
        exact commutator_le.2 fun x hx y _ => Subgroup.mem_upperCentralSeries_succ_iff.1 (u hx) y)
      φ' (fun i => o (t (a i))) (fun i => o (t (b i))) (QuotientGroup.mk'_surjective L) (by rw [QuotientGroup.ker_mk']; exact l1.trans le) (ct.comp _)
      (fun x => x.inductionOn fun w => by
        refine ((h5 p G q).1 (φ'.range.comap (QuotientGroup.mk' L)) (eq_top_iff.2 fun v _ => ?_)).ge (mem_top w)
        obtain ⟨y, f⟩ := sφ (τ v)
        rw [← mul_inv_cancel_left (o (t y)) v]
        exact mul_mem_sup ⟨y, e y⟩ (le (by rw [MonoidHom.mem_ker, map_mul, map_inv, ← e', f, inv_mul_cancel])))
      (fun x y z f => by
        have : φ' (ρ x y) = (σ x (o (t y)) : G) := congrArg (QuotientGroup.map N L (MonoidHom.id G) l2) (((h y).2 x).trans ((congrArg (σ' x) (ho _).symm).trans (hσ x _)))
        refine this.trans (QuotientGroup.eq.2 ?_)
        rw [← map_inv, ← map_mul]
        exact s1 x _ (QuotientGroup.eq.1 ((e y).symm.trans f)))
      (fun i => ⟨e _, e _⟩) (by
        rw [QuotientGroup.ker_mk']
        exact (QuotientGroup.eq_one_iff _).1 ((rel_comp_monoidHom (QuotientGroup.mk' N) _ _).symm.trans ((congrArg₂ rel (funext fun i => ho _) (funext fun i => ho _)).trans
          ((rel_comp_monoidHom t a b).trans ((congrArg t s.2.1).trans (map_one t))))))
    refine ⟨ψ, cψ, fun y => ⟨(e' y).trans ?_, (k y).2⟩⟩
    have := l1 (QuotientGroup.eq.1 ((e y).symm.trans (k y).1))
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
end
theorem q4_of (h2 : Q2) (h3 : Q3) (h5 : Q5) : Q4 := by
  intro p _ P _ _ _ _ _ g a b _ s G A _ _ _ ρ σ L _ φ α β q n le c sφ cm ab r
  obtain ⟨m, hm⟩ := q.isNilpotent.nilpotent'
  exact q4_ind σ h2 h3 s q n (fun e => (cm e).1) h5 m _ (QuotientGroup.mk' L) (hm ▸ le_top) φ α β (QuotientGroup.mk'_surjective L)
    (by rwa [QuotientGroup.ker_mk']) c sφ (fun e => (cm e).2) ab (by rwa [QuotientGroup.ker_mk'])
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
