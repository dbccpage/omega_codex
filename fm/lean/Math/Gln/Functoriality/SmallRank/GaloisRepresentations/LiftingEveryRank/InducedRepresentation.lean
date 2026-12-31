import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf

theorem harrisFields_fd_top {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : Fd Mt :=
  h.two.elim (fun ⟨_, e⟩ => e ▸ h.fdM) (fun ⟨_, s⟩ => s.2.1)

theorem tower_sup_of_disj {L L' L₂ Mt : Fld} (h : FieldTower₃ L₂ Mt) (hL : Fd L) (hL' : Fd L')
    (hLL₂ : L ≤ L₂) (hLL' : L ≤ L') (hd : LinearlyDisjointFromGalois L L' Mt) : FieldTower₃ (L₂ ⊔ L') (Mt ⊔ L') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b s rest ih =>
    obtain ⟨d, s⟩ := s
    have hab := hu.step_le s
    refine Relation.ReflTransGen.head ⟨d, step_up s hL hL' hLL₂ hLL' fun g hg => ?_⟩ (ih (hLL₂.trans hab))
    have bM := hu.le_of_fieldTower₂ rest
    obtain ⟨h, hh, hm⟩ := hd g (Gal_anti hLL₂ hg)
    refine ⟨h, ?_, Gal_anti bM hm⟩
    rw [Gal_sup]
    exact ⟨by simpa using mul_mem hg (inv_mem (Gal_anti (hab.trans bM) hm)), hh⟩

theorem harrisFields_tower {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : FieldTower₃ L Mt := by
  have t : FieldTower₃ L₂ Mt := h.twr
  rcases h.two with ⟨e, _⟩ | ⟨s, _⟩
  · exact e ▸ t
  · exact Relation.ReflTransGen.head ⟨2, s⟩ t
section

lemma harrisFields_base_le_intermediate {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : L ≤ L₂ := by
  rcases h.two with ⟨e, -⟩ | ⟨s, -⟩
  · exact e ▸ le_rfl
  · exact hu.step_le s
lemma harrisFields_intermediate_le_top {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : L₂ ≤ Mt :=
  hu.le_of_fieldTower₂ h.twr
lemma harrisFields_inducing_le_top {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : M ≤ Mt := by
  rcases h.two with ⟨-, e⟩ | ⟨-, s⟩
  · exact e ▸ le_rfl
  · exact hu.step_le s
theorem exists_harrisFieldsEveryRank_sup {c : ℕ} {L M Mt L₂ L' : Fld} {σ : Fin c → G} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hL' : Fd L')
    (hle : L ≤ L') (hd : LinearlyDisjointFromGalois L L' Mt) : ∃ σ' : Fin c → G,
      HarrisFieldsEveryRank c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' ∧ ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt := by
  have fMt := harrisFields_fd_top h
  have L₂Mt := harrisFields_intermediate_le_top h
  have LL₂ := harrisFields_base_le_intermediate h
  have MMt := harrisFields_inducing_le_top h
  have σL : ∀ j, σ j ∈ Gal L := fun j => Gal_anti LL₂ (h.mem j).1
  choose σ' hσ₀ hu₀ using fun j => hd (σ j) (σL j)
  have hσ' : ∀ j, σ' j ∈ Gal L' := hσ₀
  have hu' : ∀ j, (σ' j)⁻¹ * σ j ∈ Gal Mt := hu₀
  have σ'L₂ : ∀ j, σ' j ∈ Gal L₂ := fun j => by
    simpa using mul_mem (h.mem j).1 (inv_mem (Gal_anti L₂Mt (hu' j)))
  refine ⟨σ', ⟨h.pos, hL', fd_sup h.fdL h.fdM hL' h.le hle, le_sup_right, ?_, ?_, ?_, fun j => ?_,
    fun j c' hc => ?_, fun g hg => ?_, fun g hg x hx => ?_, fun a ha b hb => ?_⟩, fun j => ⟨hσ' j, hu' j⟩⟩
  · rcases h.two with ⟨e1, e2⟩ | ⟨s1, s2⟩
    · exact Or.inl ⟨by rw [e1, sup_eq_right.2 hle], by rw [e2]⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := step_up s1 h.fdL hL' le_rfl hle fun g hg => by
          obtain ⟨x, hx, hm⟩ := hd g hg
          exact ⟨x, by rw [sup_eq_right.2 hle]; exact hx, Gal_anti L₂Mt hm⟩
        rwa [sup_eq_right.2 hle] at this
      · exact step_up s2 h.fdL hL' h.le hle fun g hg => by
          obtain ⟨x, hx, hm⟩ := hd g (Gal_anti h.le hg)
          refine ⟨x, ?_, Gal_anti le_rfl hm⟩
          rw [Gal_sup]
          exact ⟨by simpa using mul_mem hg (inv_mem (Gal_anti MMt hm)), hx⟩
  · exact tower_sup_of_disj h.twr h.fdL hL' LL₂ hle hd
  · rw [Gal_sup, Gal_sup, Gal_sup, h.cap]
    ext x; simp only [Subgroup.mem_inf]; tauto
  · have : σ' j ∈ Gal (L₂ ⊔ L') := by rw [Gal_sup]; exact ⟨σ'L₂ j, hσ' j⟩
    exact ⟨this, Gal_anti inf_le_left this⟩
  · rw [Gal_sup, Subgroup.mem_inf]
    have cc := conj_inv hc
    refine ⟨?_, ?_⟩
    · have e : (σ' j)⁻¹ * c' * σ' j * c' = ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * c' * σ j * c') *
          (c'⁻¹ * ((σ' j)⁻¹ * σ j)⁻¹ * c'⁻¹⁻¹) := by
        group
      rw [e]
      have m1 := conj_mem_gal_of_cm₃ fMt.1 (inv_mem (hu.conj_mem (K := Mt) hc)) (inv_mem (hu' j))
      exact mul_mem (mul_mem (hu' j) (h.real j c' hc)) m1
    · have e : (σ' j)⁻¹ * c' * σ' j * c' = (σ' j)⁻¹ * (c' * σ' j * c'⁻¹) := by rw [cc]; group
      rw [e]
      exact mul_mem (inv_mem (hσ' j)) (conj_mem_gal_of_cm₃ hL'.1 (hu.conj_mem (K := L') hc) (hσ' j))
  · have hgL : g ∈ Gal L := Gal_anti hle hg
    have key : ∀ j, (σ' j)⁻¹ * g ∈ Gal (M ⊔ L') ↔ (σ j)⁻¹ * g ∈ Gal M := fun j => by
      rw [Gal_sup, Subgroup.mem_inf]
      have a : (σ' j)⁻¹ * g = ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
      constructor
      · intro z
        have := mul_mem (inv_mem (Gal_anti MMt (hu' j) : (σ' j)⁻¹ * σ j ∈ Gal M)) z.1
        rwa [a, ← mul_assoc, inv_mul_cancel, one_mul] at this
      · intro z
        exact ⟨a ▸ mul_mem (Gal_anti MMt (hu' j) : (σ' j)⁻¹ * σ j ∈ Gal M) z, mul_mem (inv_mem (hσ' j)) hg⟩
    obtain ⟨j, hj, hu1⟩ := h.rep g hgL
    exact ⟨j, (key j).2 hj, fun j' hj' => hu1 j' ((key j').1 hj')⟩
  · rw [Gal_sup, Subgroup.mem_inf] at hx ⊢
    exact ⟨h.nor g (Gal_anti (hu.totally_real_subfield_mono hle) hg) x hx.1, conj_mem_gal_of_cm₃ hL'.1 hg hx.2⟩
  · rw [Gal_sup, Subgroup.mem_inf] at ha hb ⊢
    exact ⟨h.comm a ha.1 b hb.1, mul_mem (mul_mem (mul_mem ha.2 hb.2) (inv_mem ha.2)) (inv_mem hb.2)⟩
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
lemma harrisFields_rep_mem_gal (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (j : Fin c) : σ j ∈ Gal L := Gal_anti (harrisFields_base_le_intermediate h) (h.mem j).1
lemma harrisFields_gal_top_le_gal_base (h : HarrisFieldsEveryRank c L M Mt L₂ σ) : Gal Mt ≤ Gal L := Gal_anti ((harrisFields_base_le_intermediate h).trans (harrisFields_intermediate_le_top h))
lemma harrisFields_exists_coset_perm (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L) :
    ∃ π : Fin c → Fin c, ∀ i j, (σ i)⁻¹ * g * σ j ∈ Gal M ↔ j = π i := by
  choose π hπ hu using fun i => h.rep (g⁻¹ * σ i) (mul_mem (inv_mem hg) (harrisFields_rep_mem_gal h i))
  refine ⟨π, fun i j => ⟨fun hm => hu i j ?_, fun e => ?_⟩⟩
  · simpa [mul_assoc] using inv_mem hm
  · subst e; simpa [mul_assoc] using inv_mem (hπ i)
lemma harrisFields_inv_mul_mem_gal_iff (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (i j : Fin c) : (σ i)⁻¹ * σ j ∈ Gal M ↔ i = j := by
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm h (one_mem _)
  have e : ∀ j, (σ i)⁻¹ * σ j ∈ Gal M ↔ j = π i := fun j => by simpa using hπ i j
  rw [e, ← (e i).1 (by simp), eq_comm]
lemma indA_mul (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {g : G}
    (hg : g ∈ Gal L) (g' : G) : indA M σ θ (g * g') = indA M σ θ g * indA M σ θ g' := by
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm h hg
  ext i k : 2
  have p := (hπ i _).2 rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (π i) (fun j _ hj => by
    simp only [indA, Matrix.of_apply]; rw [if_neg (by rw [hπ]; exact hj), zero_mul]) (by simp)]
  simp only [indA, Matrix.of_apply, if_pos p]
  have e : (σ i)⁻¹ * (g * g') * σ k = ((σ i)⁻¹ * g * σ (π i)) * ((σ (π i))⁻¹ * g' * σ k) := by group
  rw [e]
  simp only [mul_mem_cancel_left p]
  split_ifs with x
  · rw [hθ _ p _ x, Units.val_mul]
  · simp
lemma indA_one (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) :
    indA M σ θ 1 = 1 := by
  ext i j : 2
  simp only [indA, Matrix.of_apply, mul_one, harrisFields_inv_mul_mem_gal_iff h, Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp [hom_one hθ]
  · simp [e]
def ind (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) : Rep c (Ol l) := fun g =>
  if hg : g ∈ Gal L then
    ⟨indA M σ θ g, indA M σ θ g⁻¹, by rw [← indA_mul h hθ hg, mul_inv_cancel, indA_one h hθ],
      by rw [← indA_mul h hθ (inv_mem hg), inv_mul_cancel, indA_one h hθ]⟩ else 1
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
lemma ind_val {g : G} (hg : g ∈ Gal L) : (ind h hθ g).val = indA M σ θ g := by
  simp only [ind, dif_pos hg]
lemma ind_isInd : TensorProductLifting.IsInd L M σ θ (ind h hθ) := fun g hg i j => by rw [ind_val h hθ hg]; rfl
lemma ind_hom : IsHom (Gal L) (ind h hθ) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ind_val h hθ ha, ind_val h hθ hb, ind_val h hθ (mul_mem ha hb), indA_mul h hθ ha])
lemma ind_diag {g : G} (hg : g ∈ Gal Mt) :
    ind h hθ g = TensorProductLifting.dg (fun j x => θ ((σ j)⁻¹ * x * σ j)) g := by
  have gL := harrisFields_gal_top_le_gal_base h hg
  refine Units.ext ?_
  rw [ind_val h hθ gL]
  ext i j : 2
  have m : (σ i)⁻¹ * g * σ i ∈ Gal M := Gal_anti (harrisFields_inducing_le_top h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h i))) g hg)
  have e : (σ i)⁻¹ * g * σ j = ((σ i)⁻¹ * g * σ i) * ((σ i)⁻¹ * σ j) := by group
  simp only [indA, Matrix.of_apply, TensorProductLifting.dg, Matrix.diagonal_apply]
  rw [e, mul_mem_cancel_left m, harrisFields_inv_mul_mem_gal_iff h, ← e]
  split_ifs with x
  · subst x; rfl
  · rfl
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
lemma ind_gen {g : G} (hg : g ∈ Gal L) (i j : Fin c) : (gen (ind h hθ) g).val i j =
    if (σ i)⁻¹ * g * σ j ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := by
  show algebraMap (Ol l) (Ql l) ((ind h hθ g).val i j) = _
  rw [ind_val h hθ hg]; simp only [indA, Matrix.of_apply]; split_ifs <;> simp
lemma ind_rep (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) :
    IsRep (Gal L) (ind h hθ) := by
  have := h.fdM.1.fd
  refine ⟨ind_hom h hθ, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_⟩
  refine ContinuousOn.congr (fun g₀ _ => ContinuousAt.continuousWithinAt ?_) fun g hg => ind_gen h hθ hg i j
  have cc : Continuous fun g : G => (σ i)⁻¹ * g * σ j := by fun_prop
  by_cases hm : (σ i)⁻¹ * g₀ * σ j ∈ Gal M
  · have n := (isOpen_Gal M).mem_nhds hm
    refine (ContinuousAt.comp (f := fun g : G => (σ i)⁻¹ * g * σ j) (cθ.continuousAt n)
      cc.continuousAt).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_pos hg).symm
  · have n := (isClosed_Gal M).isOpen_compl.mem_nhds hm
    refine (continuousAt_const (y := (0 : Ql l))).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_neg hg).symm
end
end AutomorphyLifting.E.HarrisInducedRep
