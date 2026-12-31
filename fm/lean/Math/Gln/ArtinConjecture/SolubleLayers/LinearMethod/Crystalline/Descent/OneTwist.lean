import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.Naturality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ErrorTerm
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.Desc
open Submodule Site
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S S' : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ} {M' : S'.Comp ρ} {T : Stage C A ν} {x : S.Pos A}

def ch (χ : S.X) (i : ν) : S.H S.v →* C where
  toFun g := χ (S.π S.v g) * S.ψ₀ (S.v, i) g
  map_one' := by simp [ψ₀]
  map_mul' _ _ := by simp [ψ₀]; ring

def ext (χ : S.X) (i : ν) (f : S'.H S'.v → C) (g : S.H S.v) : C :=
  (f (cj E g⁻¹ (S'.base _)) - f (S'.base _)) / (1 - ch χ i (inc E (S'.base _)))

def down (χ : S.X) (i : ν) (e : S'.H S'.v → C) : S.H S.v → C :=
  ext E χ i fun g => ∑ k : Fin p, ch χ i (E.σ ^ k.1) * e (cj E (E.σ ^ k.1) g)

theorem one_sub_ch_ne_zero (c : χ.comp E.φ ∈ S'.clean) (i) : 1 - ch χ i (inc E (S'.base _)) ≠ 0 := by
  have := base_ne c (S'.v, i)
  rw [χ_inc, ψ₀, ψ_inc E] at this
  exact sub_ne_zero.2 this.symm

theorem ext_eq (c : χ.comp E.φ ∈ S'.clean) {i z t f} (hz : z ∈ S.Z₀ (S.v, i) χ)
    (h : ∀ g, f g = z (inc E g) + t * (ch χ i (inc E g) - 1)) : ext E χ i f = z := by
  ext g
  rw [ext, div_eq_iff (one_sub_ch_ne_zero E c i), h, h, inc_cj_eq_inv_mul_mul, inv_inv]
  have zb := cocycle_inc_base_eq_zero E hz
  generalize inc E _ = b at zb
  have m : ∀ a b, z (a * b) = z a + ch χ i a * z b := hz.2.2
  have e : ch χ i (g * b * g⁻¹) = ch χ i b := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have := m (g * b * g⁻¹) g
  rw [inv_mul_cancel_right, m, e] at this
  rw [e]; linear_combination (ch χ i g - 1) * zb - this

theorem tendsto_down (c : χ.comp E.φ ∈ S'.clean) (i) {e : ℕ → S'.H S'.v → C} (h : ∀ g, Tendsto (e · g) atTop (𝓝 0)) (g) :
    Tendsto (fun n => down E (S.seq χ n) i (e n) g) atTop (𝓝 0) := by
  have a (g) : Tendsto (fun n => ch (S.seq χ n) i g) atTop (𝓝 (ch χ i g)) := (Site.tendsto_apply χ _).mul_const _
  have b (g) := tendsto_finsetSum Finset.univ fun (k : Fin p) _ => (a (E.σ ^ k.1)).mul (h (cj E (E.σ ^ k.1) g))
  have := ((b (cj E g⁻¹ (S'.base _))).sub (b (S'.base _))).div ((a _).const_sub 1) (one_sub_ch_ne_zero E c i)
  rwa [sub_self, zero_div] at this

theorem vec_mem (hx : ∀ k, x k ∈ S.Z k.1 χ) {w} (h : w ∈ span A (.range (S.vec x))) (b) : w b ∈ S.Z b χ :=
  (span_le (p := (S.Z b χ).comap (LinearMap.proj (φ := fun b : S.β => S.H b.1 → A) b))).2 (by rintro _ ⟨k, rfl⟩; exact single_mem (hx k) b) h

theorem scale_mem (u : S.β → A) {w} (h : w ∈ span A (.range (S.vec x))) : (fun b => u b • w b) ∈ span A (.range (S.vec x)) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun A).1 h
  refine (mem_span_range_iff_exists_fun A).2 ⟨fun k => u k.1 * c k, funext fun b => ?_⟩
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : b = k.1
  · subst e; simp [mul_smul]
  · simp [Site.vec, e]

theorem vec_apply (u j l i) : S.vec x ⟨(u, j), l⟩ (u, i) = if j = i then x ⟨(u, j), l⟩ else 0 := by
  split_ifs with e
  · subst e; simp [Site.vec]
  · exact Pi.single_eq_of_ne (by simpa using Ne.symm e) _

theorem gauge_congr {N : S.Comp U} {u} (G : M.Gauge N T.π T.I χ u) (g : χ ∈ S.gen) {w w' : S.V A} (hw : ∀ b, w b ∈ S.Z b χ)
    (hw' : ∀ b, w' b ∈ S.Z b χ) (e : ∀ b, red C (w b) = red C (w' b)) (c t) :
    T.μ (M.diff N T.π χ u w c t) = T.μ (M.diff N T.π χ u w' c t) := by
  rw [← Finset.univ_sum_single w, ← Finset.univ_sum_single w']
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have x := basis g b
  let D := M.diff N T.π χ u ∘ₗ LinearMap.single A (fun b : S.β => S.H b.1 → A) b
  have hD (l) : D (x.κ l χ) c t ∈ T.I := G.mem _ (single_mem (x.mem l)) c t
  have e (g) : IsJet.r (C := C) (w b g) = IsJet.r (w' b g) := congrFun (e b) g
  show T.μ (D (w b) c t) = T.μ (D (w' b) c t)
  rw [BallNeighbourhood.self (x.span Classical.ofNonempty) _ (hw b), BallNeighbourhood.self (x.span Classical.ofNonempty) _ (hw' b)]
  simp [T.small _ (hD ..), e]

variable {L : Lift p A ν} {N : S.Comp L.U} {N' : S'.Comp L.U}

variable (N χ x) in
def gens : ν × Fin (S.a S.v) ⊕ ν → S'.H S'.v × ν → A :=
  Sum.elim (fun a => res E (N.m χ (S.vec x ⟨(S.v, a.1), a.2⟩))) fun j => cob E (tw χ L.U) (Pi.single j 1)

theorem cob_mem (t) : cob E (tw χ L.U) t ∈ span A (.range (gens E χ x N)) := by
  rw [pi_eq_sum_univ' t, map_sum]
  exact sum_mem fun j _ => by rw [map_smul]; exact smul_mem _ _ (subset_span ⟨.inr j, rfl⟩)

variable (h : L.Adapted S) (f : E.Fine χ)
include h f

section
variable (hx : ∀ k, x k ∈ S.Z k.1 χ)
include hx

theorem red_gens (d : _ → C) (g i) : (∑ a, d a • red C (gens E χ x N a)) (g, i) =
    (∑ l, d (.inl (i, l)) • red C (Γ := S.H S.v) (x ⟨(S.v, i), l⟩)) (inc E g) + d (.inr i) * (ch χ i (inc E g) - 1) := by
  have a (j l) : red C (gens E χ x N (.inl (j, l))) (g, i) = if j = i then red C (x ⟨(S.v, j), l⟩) (inc E g) else 0 := by
    refine (congrFun (N.red_eq χ f.gen (S.vec x ⟨(S.v, j), l⟩) (single_mem (hx _)) (S.v, i)) (inc E g)).trans ?_
    rw [vec_apply]; split_ifs <;> simp
  have b (j) : red C (gens E χ x N (.inr j)) (g, i) = if i = j then ch χ i (inc E g) - 1 else 0 := by
    by_cases e : i = j
    · subst e; simp [gens, cob, h.rep.red_eq, ch]
    · simp [gens, cob, e, h.rep.red_eq]
  simp [-red_apply, a, b, Fintype.sum_prod_type]

theorem indep_gens (li : ∀ b : S.β, LinearIndependent C fun l => red C (Γ := S.H b.1) (x ⟨b, l⟩)) : LinearIndependent C fun a => red C (gens E χ x N a) := by
  refine Fintype.linearIndependent_iff.2 fun d z => ?_
  have e := red_gens (N := N) E h f hx d
  simp only [z, Pi.zero_apply] at e
  have k (i) : ∀ l, d (.inl (i, l)) = 0 := Fintype.linearIndependent_iff.1 (li (S.v, i)) _ <|
    (ext_eq E f.gen'.1 (f := fun _ => 0) (sum_mem fun l _ => smul_mem _ _ (red_mem (hx ⟨(S.v, i), l⟩))) (e · i)).symm.trans (by ext; simp [ext])
  rintro (⟨i, l⟩ | i)
  · exact k i l
  simpa [k, sub_eq_zero, (sub_ne_zero.1 (one_sub_ch_ne_zero E f.gen'.1 i)).symm] using e (S'.base _) i

theorem res_mem_gens (n : L.IsMap N) : span A (.range (S.vec x)) ≤ (span A (.range (gens E χ x N))).comap (res E ∘ₗ N.m χ) := by
  rw [span_le]
  rintro _ ⟨⟨⟨u, j⟩, l⟩, rfl⟩
  show res E (N.m χ _) ∈ span A _
  by_cases e : u = S.v
  · subst e; exact subset_span ⟨.inl (j, l), rfl⟩
  rw [map_away E h n f.gen (w := S.vec x _) (single_mem (hx _)) fun i => Pi.single_eq_of_ne (by simp [Ne.symm e]) _]
  exact zero_mem _

theorem span_vec_le_comap_span_gens (n : L.IsMap N) (n' : L.IsMap N') {y x'} (y0 : y 0 = x) (s : E.IsSplit χ y x') :
    span A (.range (S'.vec x')) ≤ (span A (.range (gens E χ x N))).comap (pr E (tw χ L.U) ∘ₗ N'.m (χ.comp E.φ)) := by
  rw [span_le]
  rintro _ ⟨⟨⟨u, j⟩, l'⟩, rfl⟩
  show pr E _ (N'.m _ _) ∈ span A _
  by_cases e : u = S'.v
  swap
  · obtain ⟨t, ht⟩ := projection_liftMap E h n n' f 0 (w := 0) (w' := S'.vec x' ⟨(u, j), l'⟩) (fun _ => zero_mem _) (fun _ _ => zero_mem _)
      (single_mem (s.mem' _)) fun i => Pi.single_eq_of_ne (by simp [Ne.symm e]) _
    simpa [ht] using cob_mem E t
  subst e y0
  obtain ⟨k, l, e⟩ := s.at_v j l'
  obtain ⟨t, ht⟩ := projection_liftMap E h n n' f k (w := S.vec (y k) ⟨(S.v, j), l⟩) (w' := S'.vec x' ⟨(S'.v, j), l'⟩)
    (fun i => by rw [vec_apply]; split_ifs with e; exacts [e ▸ s.mem k ⟨(S.v, j), l⟩, zero_mem _])
    (by rintro rfl; exact single_mem (hx _)) (single_mem (s.mem' _))
    (fun i => by rw [vec_apply, vec_apply]; split_ifs; exacts [funext fun g => e _ _ rfl, rfl])
  rw [ht]
  refine add_mem ?_ (cob_mem E t)
  split_ifs with k0
  · subst k0; exact smul_of_tower_mem _ _ (res_mem_gens E h f hx n (subset_span ⟨_, rfl⟩))
  · simp

end

variable (n : L.IsMap N) (n' : L.IsMap N') (has : X.Has ρ) (z : ∀ (g : S.H S.v) i j, (T.π * ρ g - L.U g * T.π) i j ∈ next T)
include has z

omit h f in
theorem projection_act_congr {c c'} (P : E.IsConjugateSumMultiple χ c' c) :
    ∃ t, ∀ a, (pr E (tw χ L.U) (S'.act T.π c') - p • res E (S.act T.π c) - cob E (tw χ L.U) t) a ∈ next T := by
  obtain ⟨t, ht⟩ := P
  refine ⟨T.π *ᵥ t, fun ⟨g, i⟩ => ?_⟩
  have k (g : S.H S.v) (v : ν → A) : Ideal.Quotient.mk (next T) ((T.π *ᵥ X.tw X.ι χ (X.dec _ g) *ᵥ v) i) =
      Ideal.Quotient.mk _ ((tw χ L.U g *ᵥ T.π *ᵥ v) i) := by
    rw [Ideal.Quotient.eq, ← Pi.sub_apply, Geo.tw, ← has, X.tor_dec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mulVec]
    exact smul_of_tower_mem _ _ (sum_mem fun j _ => Ideal.mul_mem_right _ _ (z g i j))
  have ac (S : Site p C A ν) (c : S.V A) (g : S.H S.v) (j) : S.act T.π c (S.v, j) g = (T.π *ᵥ fun j => c (S.v, j) g) j := by
    simp [act_apply, Matrix.mulVec, dotProduct]
  have := congrArg (fun v => Ideal.Quotient.mk (next T) ((T.π *ᵥ v) i))
    (ht (inc E g) (fun k => cj E (E.σ ^ k.1) g) fun k => (congrArg Subtype.val (inc_cj_eq_inv_mul_mul E _ g) :))
  simp only [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, map_sum, map_add, map_sub, k] at this
  rw [sub_sub, Pi.sub_apply, ← Ideal.Quotient.eq]
  simp only [pr, res, LinearMap.coe_mk, AddHom.coe_mk, ac, Finset.sum_apply, map_sum]
  exact this

include n n'
variable {u : S.β → A} {u' : S'.β → A} (G : M.Gauge N T.π T.I χ u) (G' : M'.Gauge N' T.π T.I (χ.comp E.φ) u')
include G G'

theorem mem_position (hx : ∀ k, x k ∈ S.Z k.1 χ) (li : ∀ b : S.β, LinearIndependent C fun l => red C (Γ := S.H b.1) (x ⟨b, l⟩)) {y x'} (y0 : y 0 = x)
    (s : E.IsSplit χ y x') {w w'} (hw : w ∈ span A (.range (S.vec x))) (hw' : w' ∈ span A (.range (S'.vec x')))
    (P : E.IsConjugateSumMultiple χ (M'.m (χ.comp E.φ) w') (M.m χ w)) {i e e'} (he : ∀ g, T.μ (M.diff N T.π χ u w (S.v, i) g) = e g)
    (he' : ∀ g, T.μ (M'.diff N' T.π (χ.comp E.φ) u' w' (S'.v, i) g) = e' g) (m : e ∈ S.Z₀ (S.v, i) χ) :
    ∃ d : _ → C, down E χ i e' = p • e + ∑ l, d l • red C (Γ := S.H S.v) (x ⟨(S.v, i), l⟩) := by
  obtain ⟨t, ht⟩ := projection_act_congr E has z P
  have mem : pr E (tw χ L.U) (M'.diff N' T.π (χ.comp E.φ) u' w') - p • res E (M.diff N T.π χ u w) -
      (pr E (tw χ L.U) (S'.act T.π (M'.m (χ.comp E.φ) w')) - p • res E (S.act T.π (M.m χ w)) - cob E (tw χ L.U) t) ∈
      span A (.range (gens E χ x N)) := by
    have a := res_mem_gens E h f hx n (scale_mem u hw)
    have b := span_vec_le_comap_span_gens E h f hx n n' y0 s (scale_mem u' hw')
    rw [Submodule.mem_comap, LinearMap.comp_apply] at a b
    convert add_mem (sub_mem (nsmul_mem a p) b) (cob_mem E t) using 1
    simp only [diff_apply, map_sub, smul_sub]; abel
  have I' := G'.mem _ (vec_mem s.mem' hw')
  have I := G.mem _ (vec_mem hx hw)
  generalize M'.diff N' T.π (χ.comp E.φ) u' w' = D' at *
  generalize M.diff N T.π χ u w = D at *
  obtain ⟨d, hd⟩ := μ_mem T (indep_gens E h f hx li) mem fun a => by
    refine sub_mem (sub_mem ?_ (nsmul_mem (I (S.v, _) _) p)) (ht a).1
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    exact sum_mem fun k _ => sum_mem fun j _ => Ideal.mul_mem_left _ _ (I' (S'.v, j) _)
  refine ⟨fun l => d (.inl (i, l)), ext_eq E f.gen'.1 (t := d (.inr i))
    (add_mem (nsmul_mem m p) (sum_mem fun l _ => smul_mem _ _ (red_mem (hx ⟨(S.v, i), l⟩)))) fun g => ?_⟩
  have a := hd (g, i)
  have b : T.μ (pr E (tw χ L.U) D' (g, i)) = ∑ k : Fin p, ch χ i (E.σ ^ k.1) * e' (cj E (E.σ ^ k.1) g) := by
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Matrix.mulVec, dotProduct, map_sum, T.small _ (I' _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize E.σ ^ k.1 = s
    simp [h.rep.red_eq, ch, he']
  rw [red_gens E h f hx, Pi.sub_apply, map_sub, (ht _).2, Pi.sub_apply, map_sub, b, Pi.smul_apply, map_nsmul,
    show T.μ (res E D (g, i)) = e (inc E g) from he _] at a
  rw [Pi.add_apply, Pi.smul_apply]
  linear_combination a

omit h f has z n n' G G' in
theorem exists_pos (g : χ ∈ S.gen) {k : S.V C} (hk : ∀ b, k b ∈ S.Z₀ b χ) (φ : ∀ b : S.β, Module.Dual C (S.H b.1 → C)) (z : ∀ b, φ b (k b) = 0) :
    ∃ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) ∧ (∀ b : S.β, LinearIndependent C fun l => red C (Γ := S.H b.1) (x ⟨b, l⟩)) ∧ LinearIndependent C (S.vec₀ x) ∧
      k ∈ span C (.range (S.vec₀ x)) ∧ ∀ b l, φ b (red C (Γ := S.H b.1) (x ⟨b, l⟩)) = 0 := by
  have li (b) : LinearIndependent C fun l => red C ((basis g b).κ l χ) := Fintype.linearIndependent_iff.2 fun d e l => by
    simpa [BallNeighbourhood.self ((basis g b).dual Classical.ofNonempty)] using congrFun e ((basis g b).g l)
  choose y i m s using fun b => exists_through (a := S.a b.1) (li b) (fun l => red_mem ((basis g b).mem l))
    (by have := S.two_le b.1; omega) (hk b) (φ b) (z b)
  choose x hx e using fun b l => exists_red g (m b l).1
  obtain rfl := funext₂ e
  have li' := Pi.linearIndependent_single (R := C) (Ms := fun b : S.β => S.H b.1 → C) _ i
  refine ⟨fun k => x k.1 k.2, fun k => hx _ _, i, li', ?_, fun b l => (m b l).2⟩
  rw [← Finset.univ_sum_single k]
  refine Submodule.sum_mem _ fun b _ => ?_
  have := apply_mem_span_image_of_mem_span (LinearMap.single C (fun b : S.β => S.H b.1 → C) b) (s b (by have := S.two_le b.1; omega))
  refine span_mono ?_ this
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact ⟨⟨b, l⟩, rfl⟩

theorem descent (a : E.Ascends M M') {w : S.V A} {w' : S'.V A} (hw : ∀ b, w b ∈ S.Z b χ) (hw' : ∀ b, w' b ∈ S'.Z b (χ.comp E.φ))
    (r : ∀ y' b, E.Res X.ι₀ χ 0 (fun b => red C (w b)) y' → y' b (S'.base _) = 0 → y' b = red C (w' b)) {i}
    (m : (fun g => T.μ (M.diff N T.π χ u w (S.v, i) g)) ∈ S.Z₀ (S.v, i) χ) :
    down E χ i (fun g => T.μ (M'.diff N' T.π (χ.comp E.φ) u' w' (S'.v, i) g)) - p • (fun g => T.μ (M.diff N T.π χ u w (S.v, i) g)) ∈
      span C {red C (w (S.v, i))} := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨x, hx, li, li', sp, k⟩ := exists_pos f.gen (fun b => red_mem (hw b)) (Pi.single (S.v, i) φ) fun b => by
    by_cases e : b = (S.v, i)
    · subst e; rw [Pi.single_eq_same]; exact (mem_dualAnnihilator _).1 hφ _ (mem_span_singleton_self _)
    · rw [Pi.single_eq_of_ne e]; rfl
  obtain ⟨y, x', y0, s, a⟩ := a χ f x hx li'
  obtain ⟨v, hv, v', hv', e, R, P⟩ := a _ sp
  obtain ⟨d, hd⟩ := mem_position E h f n n' has z G G' hx li y0 s hv hv' P (gauge_congr G f.gen (vec_mem hx hv) hw e (S.v, i))
    (gauge_congr G' f.gen' (vec_mem s.mem' hv') hw' (fun b => r _ b R (red_mem (vec_mem s.mem' hv' b)).2.1) (S'.v, i)) m
  have k := k (S.v, i)
  rw [Pi.single_eq_same] at k
  rw [hd, add_sub_cancel_left]; simp [k]

end ArtinSoluble.L.Crys.Desc
