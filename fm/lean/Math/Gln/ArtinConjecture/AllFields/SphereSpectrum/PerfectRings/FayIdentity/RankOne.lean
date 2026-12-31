import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.KroneckerCocycle
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.Combinatorics
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
open ArtinSoluble.Z.K (Af Pl idem cob)
open Kron
variable {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  {p : ℕ} {P : Set (Pl E)} {χ : Eˣ →* k} (κ : Kron p 1 P χ) {φ : half P × half Pᶜ → k} {u v w : W E}

def al (v : LVx E J) : Submodule E (Kron.Rat E J) := alongSub v.2

lemma allow {s : List (Vx E J)} (h : s.Pairwise (Adj al)) : (aff J P χ).allowed s := fun _ hu _ hv =>
  (List.Pairwise.forall_of_forall_of_flip (fun _ _ => adj_self _) h
    (h.imp fun a => ⟨sub_mem_comm_iff.1 a.2, sub_mem_comm_iff.1 a.1⟩) hu hv).2

variable (P) in
def j₁ : (Unit → Af E) ≃ₜ half P × half Pᶜ := (Homeomorph.funUnique Unit _).trans (sp P)
lemma j₁_apply (y) : j₁ P y = (hl P (y ()), hl Pᶜ (y ())) := rfl
lemma j₁_pt (t : Kron.Rat E Unit) (y) : j₁ P (pt P t + y) = j₁ P y + (t.1 () • 1, t.2 () • 1) := by
  rw [add_comm]
  simp only [j₁_apply, Pi.add_apply, map_add, hl_pt_eq_fst_smul, hl_compl_pt_eq_snd_smul, Prod.mk_add_mk]

def sb (i : Bool) : Submodule E (Unit → E) := cond i ⊤ ⊥
def rt (b a : E) : Kron.Rat E Unit := (fun _ => b, fun _ => a)
def vx (g : GL Unit E) (u : W E) : Vx E Unit := ((g, sb u.1), rt u.2.1 u.2.2)

lemma rankOnePoint_mem_along {b a : E} {i} (h : b = 0 ∨ i = false) (h' : a = 0 ∨ i = true) : rt b a ∈ along (sb i) := by
  cases i <;> simp_all [along, sb, rt, ← Pi.zero_def]

lemma adj_vertex_of_edge (g g' : GL Unit E) (h : Edge u v) : Adj al (vx g u) (vx g' v) :=
  ⟨rankOnePoint_mem_along (b := u.2.1 - v.2.1) (a := u.2.2 - v.2.2) (h.1.imp sub_eq_zero.2 And.left) (h.2.imp sub_eq_zero.2 And.left),
    rankOnePoint_mem_along (b := u.2.1 - v.2.1) (a := u.2.2 - v.2.2) (h.1.imp sub_eq_zero.2 And.right) (h.2.imp sub_eq_zero.2 And.right)⟩

lemma allow₂ (h : Edge u v) : (aff Unit P χ).allowed [vx 1 u, vx 1 v] := allow (by simp [adj_vertex_of_edge, h])
lemma allow₃ (f g h) (a : Edge u v) (b : Edge u w) (c : Edge v w) : (aff Unit P χ).allowed [vx f u, vx g v, vx h w] :=
  allow (by simp [adj_vertex_of_edge, a, b, c])

def ed (φ : half P × half Pᶜ → k) (u v : W E) : k := I κ (j₁ P) [vx 1 u, vx 1 v] φ

lemma I_add (s : IsSch φ) (f g h) (a : Edge u v) (b : Edge u w) (c : Edge v w) :
    I κ (j₁ P) [vx f u, vx h w] φ = I κ (j₁ P) [vx f u, vx g v] φ + I κ (j₁ P) [vx g v, vx h w] φ := by
  have := I_closed κ (j₁ P) (allow₃ f g h a b c) s
  simp only [cob] at this
  linear_combination -this

lemma ed_self_eq_zero (s : IsSch φ) (u : W E) : ed κ φ u u = 0 := left_eq_add.1 (I_add κ s 1 1 1 (.refl u) (.refl u) (.refl u))

lemma ed_translate (s : IsSch φ) (b a : E) (h : Edge u v) :
    ed κ (fun y => φ (y + (b • 1, a • 1))) u v = ed κ φ (u.1, b + u.2.1, a + u.2.2) (v.1, b + v.2.1, a + v.2.2) :=
  I_tr κ (j₁ P) (allow₂ h) s (rt b a) (· + (b • 1, a • 1)) (j₁_pt _)

lemma ed_dif_eq_sub (s : IsSch φ) (b a : E) (h : Edge u v) :
    ed κ (dif (b • 1, a • 1) φ) u v = ed κ φ (u.1, b + u.2.1, a + u.2.2) (v.1, b + v.2.1, a + v.2.2) - ed κ φ u v := by
  rw [← ed_translate κ s b a h]; exact map_sub (I κ _ _) _ _

variable (k P) in
lemma exists_bump : ∃ ψ : half P → k, IsSch ψ ∧ ψ 0 = 1 := by
  obtain ⟨U, t, m⟩ := exists_test (y := (0 : half P)) Filter.univ_mem
  exact ⟨_, schwartz_indicator t, Set.indicator_of_mem m _⟩

def bump : half P → k := (exists_bump k P).choose
lemma isSchwartz_bump : IsSch (bump : half P → k) := (exists_bump k P).choose_spec.1
@[simp] lemma bump_zero : (bump : half P → k) 0 = 1 := (exists_bump k P).choose_spec.2

def data : KernelData E (half P) (half Pᶜ) k where
  μ := I κ (j₁ P) [vx 1 (false, 0, 0), vx 1 (true, 0, 0)]
  α b := I κ (j₁ P) [vx 1 (false, 0, 0), vx 1 (false, b, 0)] ∘ₗ LinearMap.mulRight k (bump ·.2) ∘ₗ LinearMap.funLeft k k Prod.fst
  β a := -(I κ (j₁ P) [vx 1 (true, 0, 0), vx 1 (true, 0, a)] ∘ₗ LinearMap.mulLeft k (bump ·.1) ∘ₗ LinearMap.funLeft k k Prod.snd)

lemma α_eq (s : IsSch φ) (b : E) : (data κ).α b (fun x => φ (x, 0)) = ed κ φ (false, 0, 0) (false, b, 0) := by
  have s' : IsSch fun x => φ (x, 0) := schwartz_comp_closedEmbedding s
    (Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop))
  refine I_supp κ (j₁ P) (allow₂ (by simp [Edge])) (schwartz_mul_prod s' isSchwartz_bump) s fun y m => ?_
  have h := (m _ List.mem_cons_self).2 (Pi.single () 1) (by simp [vx, sb])
  rw [show (vx 1 (false, (0 : E), 0)).2 = 0 from rfl, pt_zero, sub_zero, pair_single] at h
  have : hl Pᶜ (y ()) = 0 := Subtype.ext h
  simp [j₁_apply, this]

lemma β_eq (s : IsSch φ) (a : E) : (data κ).β a (fun l => φ (0, l)) = -ed κ φ (true, 0, 0) (true, 0, a) := by
  have s' : IsSch fun l => φ (0, l) := schwartz_comp_closedEmbedding s
    (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd (by fun_prop))
  refine congrArg Neg.neg <| I_supp κ (j₁ P) (allow₂ (by simp [Edge])) (schwartz_mul_prod isSchwartz_bump s') s fun y m => ?_
  have h := (m _ List.mem_cons_self).1 (Pi.single () 1) (by simp [vx, sb])
  rw [show (vx 1 (true, (0 : E), 0)).2 = 0 from rfl, pt_zero, sub_zero, pair_single] at h
  have : hl P (y ()) = 0 := Subtype.ext h
  simp [j₁_apply, this]

lemma Θ_eq (s : IsSch φ) (b a : E) : (data κ).Θ b a φ = pochhammerOctagon b a (ed κ φ) := by
  have m (φ) : (data κ).μ φ = ed κ φ (false, 0, 0) (true, 0, 0) := rfl
  rw [KernelData.Θ, α_eq κ (isSchwartz_dif s _), β_eq κ (isSchwartz_dif s _), m, ← zero_smul E (1 : half P), ← zero_smul E (1 : half Pᶜ),
    ed_dif_eq_sub κ (isSchwartz_dif s _), ed_dif_eq_sub κ s, ed_dif_eq_sub κ s, ed_dif_eq_sub κ s, ed_dif_eq_sub κ s]
  · simp only [pochhammerOctagon, add_zero, zero_add]; ring
  all_goals simp [Edge]

lemma ed_indicator {U} (t : IsTest .univ U) (h : Edge u v) : ed κ (((j₁ P).symm ⁻¹' U).indicator 1) u v = κ.c Unit [vx 1 u, vx 1 v] U :=
  (I_ind κ _ (allow₂ h) (test_pre (j₁ P).symm.isHomeomorph t)).trans (congrArg _ ((j₁ P).toEquiv.preimage_symm_preimage U))

lemma isOf : (data κ).IsOf κ := fun _ t => ed_indicator κ (u := (false, 0, 0)) (v := (true, 0, 0)) t (by simp [Edge])

lemma exists_per {U} (t : IsTest .univ U) {b a : E} (h : (pt P (rt b a) + ·) '' U = U) : ∃ φ : half P × half Pᶜ → k,
    IsSch φ ∧ (∀ y, φ (y + (b • 1, a • 1)) = φ y) ∧ ∀ u v, Edge u v → ed κ φ u v = κ.c Unit [vx 1 u, vx 1 v] U := by
  refine ⟨_, schwartz_indicator (test_pre (j₁ P).symm.isHomeomorph t), (j₁ P).surjective.forall.2 fun y => ?_, fun _ _ => ed_indicator κ t⟩
  refine Set.indicator_eq_indicator ?_ rfl
  have : j₁ P y + (b • 1, a • 1) = j₁ P (pt P (rt b a) + y) := (j₁_pt (rt b a) y).symm
  simp only [this, Set.mem_preimage, Homeomorph.symm_apply_apply]
  conv_lhs => rw [← h]
  exact (add_right_injective _).mem_set_image

lemma trα [CharP k p] : IsTrace (data κ).α where
  add a a' ψ s₀ := by
    obtain ⟨φ, s, rfl⟩ : ∃ φ : half P × half Pᶜ → k, IsSch φ ∧ ψ = fun x => φ (x, 0) := ⟨_, schwartz_mul_prod s₀ isSchwartz_bump, by simp⟩
    have := (α_eq κ (schwartz_translate s (a • 1, (0 : E) • 1)) a').trans (ed_translate κ s a 0 (by simp [Edge]))
    simp only [zero_smul, Prod.mk_add_mk, add_zero] at this
    rw [α_eq κ s, α_eq κ s, this]
    apply I_add κ s <;> simp [Edge]
  ne := by
    obtain ⟨t, U, tU, h, e⟩ : IsMonic P p 1 (κ.c Unit) ⊥ := κ.monic Unit
    obtain ⟨b, hb⟩ : ∃ b, t 0 = rt b 0 := ⟨(t 0).1 (), Prod.ext rfl (h 0).1.2⟩
    obtain ⟨φ, s, per, val⟩ := exists_per κ tU (b := b) (a := 0) (hb ▸ (h 0).2)
    refine ⟨b, fun x => φ (x, 0), schwartz_comp_closedEmbedding s (Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl)
      continuous_fst (by fun_prop)), funext fun x => sub_eq_zero.2 (by simpa using per (x, 0)), ?_⟩
    rw [α_eq κ s, val _ _ (by simp [Edge])]
    rw [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at e
    have : κ.c Unit [((1, ⊥), 0), ((1, ⊥), rt b 0)] U = 1 := by simpa [kuhn, List.ofFn_succ, hb] using e
    exact ne_zero_of_eq_one this

lemma trβ (h : ∃ (a : Unit → E) (U : _), IsTest .univ U ∧ (pt P (0, a) + ·) '' U = U ∧ κ.c Unit [((1, ⊤), 0), ((1, ⊤), 0, a)] U ≠ 0) :
    IsTrace (data κ).β where
  add a a' ψ s₀ := by
    obtain ⟨φ, s, rfl⟩ : ∃ φ : half P × half Pᶜ → k, IsSch φ ∧ ψ = fun x => φ (0, x) := ⟨_, schwartz_mul_prod isSchwartz_bump s₀, by simp⟩
    have := β_eq κ (schwartz_translate s ((0 : E) • 1, a • 1)) a'
    rw [ed_translate κ s 0 a (by simp [Edge])] at this
    simp only [zero_smul, Prod.mk_add_mk, add_zero] at this
    rw [β_eq κ s, β_eq κ s, this, ← neg_add, neg_inj]
    apply I_add κ s <;> simp [Edge]
  ne := by
    obtain ⟨a, U, tU, h, e⟩ := h
    obtain ⟨φ, s, per, val⟩ := exists_per κ tU (b := 0) (a := a ()) h
    refine ⟨a (), fun x => φ (0, x), schwartz_comp_closedEmbedding s (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl)
      continuous_snd (by fun_prop)), funext fun x => sub_eq_zero.2 (by simpa using per (0, x)), ?_⟩
    rw [β_eq κ s, val _ _ (by simp [Edge]), neg_ne_zero]
    exact e

lemma scal (γ : E) (h : γ ≠ 0) : ∃ c : k, ∀ b a φ, IsSch φ →
    (data κ).Θ b a (fun y => φ (γ⁻¹ • y.1, γ • y.2)) = c * (data κ).Θ (γ⁻¹ * b) (γ * a) φ := by
  obtain ⟨g, g1, g2⟩ : ∃ g : GL Unit E, (∀ i j, g.val i j = γ) ∧ ∀ i j, g⁻¹.val i j = γ⁻¹ :=
    ⟨⟨.of fun _ _ => γ, .of fun _ _ => γ⁻¹, by ext; simp [Matrix.mul_apply, h], by ext; simp [Matrix.mul_apply, h]⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  let g' (y : half P × half Pᶜ) := (γ⁻¹ • y.1, γ • y.2)
  have e (y) : j₁ P (act P g y) = g' (j₁ P y) := by simp only [j₁_apply, hl_act_eq_sum_inv, hl_compl_act_eq_sum, g1, g2, Fintype.sum_unique, g']
  let m (u : W E) : W E := (u.1, γ⁻¹ * u.2.1, γ * u.2.2)
  have hm (u) : Prod.map (actVx g) (actRat g) (vx 1 u) = vx g (m u) := by
    refine Prod.ext (Prod.ext (mul_one g) ?_) (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    · show (sb u.1).map _ = sb u.1
      cases u.1
      · exact Submodule.map_bot _
      · exact Submodule.ext fun f => mem_map_gl g f ⊤
    all_goals simp only [vx, Prod.map, actRat, rt, m, Matrix.vecMul, Matrix.mulVec, dotProduct, g1, g2, Fintype.sum_unique, mul_comm]
  refine ⟨χ g.det, fun b a φ s => ?_⟩
  rw [Θ_eq κ s, Θ_eq κ (schwartz_comp_closedEmbedding s (homeo_conj (j₁ P) (actHomeo P g).isHomeomorph e).isClosedEmbedding)]
  let f (u) := I κ (j₁ P) [vx 1 u, vx g u] φ
  rw [oct_congr_on_edges (e' := fun u v => χ g.det * (ed κ φ (m u) (m v) + f (m v) - f (m u)))]
  · clear_value f
    simp only [pochhammerOctagon, m, mul_zero]; ring
  · intro u v a
    have a' : Edge (m u) (m v) := ⟨a.1.imp_left (congrArg (γ⁻¹ * ·)), a.2.imp_left (congrArg (γ * ·))⟩
    refine (I_act κ _ (allow₂ a) s g g' e).trans ?_
    simp only [List.map, hm, ed, f]
    rw [← I_add κ s 1 1 g a' a' (.refl _), I_add κ s 1 g g (.refl _) a' a', add_sub_cancel_left]

end ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
