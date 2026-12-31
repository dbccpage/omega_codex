import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.EventuallyPeriodicSeries
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om] (Γ J₀ : Subgroup G)

def Gd (f : G → Om) : Prop := ∃ J, (J ≤ J₀ ∧ J.relIndex J₀ ≠ 0) ∧ HasFiniteDoubleCosetSupport Γ J f
def nm (f : G → Om) : Om := if h : Gd Γ J₀ f then ms Γ h.choose f / (h.choose.relIndex J₀ : Om) else 0

variable {Γ J₀} [CharZero Om]
theorem ms_div_relIndex_eq_of_le (lv : MassLevelChange) {J J' : Subgroup G} (h : J ≤ J₀) (h' : J' ≤ J) (hi : J'.relIndex J₀ ≠ 0) {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f) :
    HasFiniteDoubleCosetSupport Γ J' f ∧ ms Γ J' f / (J'.relIndex J₀ : Om) = ms Γ J f / (J.relIndex J₀ : Om) := by
  have e := Subgroup.relIndex_mul_relIndex J' J J₀ h' h
  have h1 : J'.relIndex J ≠ 0 := fun h0 => hi (by rw [← e, h0, zero_mul])
  obtain ⟨a, b⟩ := (lv G Om Γ J J' h' h1 f).1 hf
  refine ⟨a, ?_⟩
  rw [b, ← e, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast h1)]

theorem normalisedMass_eq_div_relIndex (lv : MassLevelChange) {J : Subgroup G} (h : J ≤ J₀) (hi : J.relIndex J₀ ≠ 0) {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f) :
    nm Γ J₀ f = ms Γ J f / (J.relIndex J₀ : Om) := by
  have hg : Gd Γ J₀ f := ⟨J, ⟨h, hi⟩, hf⟩
  rw [nm, dif_pos hg]
  obtain ⟨⟨a, b⟩, c⟩ := hg.choose_spec
  have i := Subgroup.relIndex_inf_ne_zero hi b
  rw [← (ms_div_relIndex_eq_of_le lv h inf_le_left i hf).2, (ms_div_relIndex_eq_of_le lv a inf_le_right i c).2]

theorem invariant_mono_subgroup {J J' : Subgroup G} (h : J' ≤ J) {f : G → Om} (hf : IsBiInvariant₂ Γ J f) : IsBiInvariant₂ Γ J' f := fun g γ hγ u hu => hf g γ hγ u (h hu)

theorem nm_add (m0 : M0) (lv : MassLevelChange) {f f' : G → Om} (h : Gd Γ J₀ f) (h' : Gd Γ J₀ f') :
    Gd Γ J₀ (f + f') ∧ nm Γ J₀ (f + f') = nm Γ J₀ f + nm Γ J₀ f' := by
  obtain ⟨J, ⟨a, b⟩, c⟩ := h
  obtain ⟨J', ⟨a', b'⟩, c'⟩ := h'
  have i := Subgroup.relIndex_inf_ne_zero b b'
  have d := (ms_div_relIndex_eq_of_le lv a inf_le_left i c).1
  have d' := (ms_div_relIndex_eq_of_le lv a' inf_le_right i c').1
  have l : J ⊓ J' ≤ J₀ := inf_le_left.trans a
  obtain ⟨e, e'⟩ := (m0 G Om Γ _ f f' d).1 d'
  exact ⟨⟨_, ⟨l, i⟩, e⟩, by rw [normalisedMass_eq_div_relIndex lv l i e, normalisedMass_eq_div_relIndex lv l i d, normalisedMass_eq_div_relIndex lv l i d', e', add_div]⟩

theorem finiteMass_mul_of_invariant (m0 : M0) (lv : MassLevelChange) {f f' : G → Om} (h : Gd Γ J₀ f) {J' : Subgroup G} (b' : J'.relIndex J₀ ≠ 0) (h' : IsBiInvariant₂ Γ J' f') :
    Gd Γ J₀ (f * f') := by
  obtain ⟨J, ⟨a, b⟩, c⟩ := h
  have i := Subgroup.relIndex_inf_ne_zero b b'
  exact ⟨_, ⟨inf_le_left.trans a, i⟩, (m0 G Om Γ _ f f' (ms_div_relIndex_eq_of_le lv a inf_le_left i c).1).2.1 (invariant_mono_subgroup inf_le_right h')⟩

theorem nm_smul (m0 : M0) (lv : MassLevelChange) {f : G → Om} (h : Gd Γ J₀ f) (c : Om) :
    Gd Γ J₀ (c • f) ∧ nm Γ J₀ (c • f) = c * nm Γ J₀ f := by
  obtain ⟨J, ⟨a, b⟩, d⟩ := h
  have e : HasFiniteDoubleCosetSupport Γ J (c • f) := by
    have := (m0 G Om Γ _ f (fun _ => c) d).2.1 fun _ _ _ _ _ => rfl
    convert this using 1; ext; simp [mul_comm]
  exact ⟨⟨_, ⟨a, b⟩, e⟩, by rw [normalisedMass_eq_div_relIndex lv a b e, normalisedMass_eq_div_relIndex lv a b d, (m0 G Om Γ _ f f d).2.2.1, mul_div_assoc]⟩

theorem nm_zero : Gd Γ J₀ (0 : G → Om) ∧ nm Γ J₀ (0 : G → Om) = 0 :=
  ⟨⟨J₀, ⟨le_rfl, by simp⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩, by unfold nm; split_ifs <;> simp [ms]⟩

theorem normalisedMass_sum (m0 : M0) (lv : MassLevelChange) {ι : Type} (s : Finset ι) (f : ι → G → Om) (h : ∀ i ∈ s, Gd Γ J₀ (f i)) :
    Gd Γ J₀ (∑ i ∈ s, f i) ∧ nm Γ J₀ (∑ i ∈ s, f i) = ∑ i ∈ s, nm Γ J₀ (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using nm_zero
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← i2]
    exact nm_add m0 lv (h a (Finset.mem_insert_self _ _)) i1

theorem fs_tr (m0 : M0) {J : Subgroup G} {f : G → Om} (h : HasFiniteDoubleCosetSupport Γ J f) (y : G) :
    HasFiniteDoubleCosetSupport Γ (MulAut.conj y • J) (fun g => f (g * y)) ∧ ms Γ (MulAut.conj y • J) (fun g => f (g * y)) = ms Γ J f := by
  simpa using (m0 G Om Γ J f f h).2.2.2 1 y

theorem normalisedMass_translate (m0 : M0) (lv : MassLevelChange) {f : G → Om} (h : Gd Γ J₀ f) (y : G) (hy : y ∈ J₀ ∨ y ∈ Subgroup.center G) :
    nm Γ J₀ (fun g => f (g * y)) = nm Γ J₀ f := by
  obtain ⟨J, ⟨a, b⟩, d⟩ := h
  have e : MulAut.conj y • J₀ = J₀ := by
    ext g
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    rcases hy with hy | hy
    · rw [J₀.mul_mem_cancel_right hy, J₀.mul_mem_cancel_left (J₀.inv_mem hy)]
    · rw [mul_assoc, Subgroup.mem_center_iff.mp hy g, inv_mul_cancel_left]
  have i : (MulAut.conj y • J).relIndex J₀ = J.relIndex J₀ := by
    conv_lhs => rw [← e]
    exact Subgroup.relIndex_pointwise_smul _ _ _
  obtain ⟨t1, t2⟩ := fs_tr m0 d y
  rw [normalisedMass_eq_div_relIndex lv a b d, normalisedMass_eq_div_relIndex lv (e ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr a) (i ▸ b) t1, t2, i]

theorem gd_and_nm_eq_zero_iff_ms_eq_zero (lv : MassLevelChange) {J : Subgroup G} {f : G → Om} (h : HasFiniteDoubleCosetSupport Γ J f) (h1 : J.relIndex J₀ ≠ 0) (h2 : J₀.relIndex J ≠ 0) :
    Gd Γ J₀ f ∧ (nm Γ J₀ f = 0 ↔ ms Γ J f = 0) := by
  rw [← Subgroup.inf_relIndex_right] at h1
  rw [← Subgroup.inf_relIndex_left] at h2
  obtain ⟨a, b⟩ := (lv G Om Γ J _ inf_le_left h2 f).1 h
  refine ⟨⟨_, ⟨inf_le_right, h1⟩, a⟩, ?_⟩
  rw [normalisedMass_eq_div_relIndex lv inf_le_right h1 a, b]; simp [h1, h2]

theorem nm_translate_eq_zero (m0 : M0) (lv : MassLevelChange) {f : G → Om} (h : Gd Γ J₀ f) (y : G) (h1 : (MulAut.conj y • J₀).relIndex J₀ ≠ 0)
    (h2 : (MulAut.conj y⁻¹ • J₀).relIndex J₀ ≠ 0) :
    Gd Γ J₀ (fun g => f (g * y)) ∧ (nm Γ J₀ f = 0 → nm Γ J₀ (fun g => f (g * y)) = 0) := by
  obtain ⟨J, ⟨a, b⟩, d⟩ := h
  obtain ⟨t1, t2⟩ := fs_tr m0 d y
  rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj y), map_inv, smul_inv_smul] at h2
  obtain ⟨s1, s2⟩ := gd_and_nm_eq_zero_iff_ms_eq_zero (J₀ := J₀) lv t1
    (Subgroup.relIndex_ne_zero_trans (by rwa [Subgroup.relIndex_pointwise_smul]) h1)
    (fun h0 => h2 (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr a) h0))
  refine ⟨s1, fun h0 => s2.mpr ?_⟩
  rw [normalisedMass_eq_div_relIndex lv a b d] at h0
  rw [t2]; simpa [b] using h0

theorem fs_up {J : Subgroup G} {f : G → Om} (h : Gd Γ J₀ f) (lv : MassLevelChange) (b' : J.relIndex J₀ ≠ 0) (hi : IsBiInvariant₂ Γ J f)
    (hs : ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) : HasFiniteDoubleCosetSupport Γ J f := by
  obtain ⟨J', ⟨a, b⟩, c⟩ := h
  have d := (ms_div_relIndex_eq_of_le lv a inf_le_left (Subgroup.relIndex_inf_ne_zero b b') c).1
  have key : ∀ (J : Subgroup G), IsBiInvariant₂ Γ J f → ∀ g, f (Quot.out (Quot.mk _ g : DoubleCosetQuotient₃ Γ J)) = f g := fun J hJ g => by
    let l : DoubleCosetQuotient₃ Γ J → Om := Quot.lift f (by rintro g _ ⟨γ, hγ, u, hu, rfl⟩; exact (hJ g γ hγ u hu).symm)
    exact congrArg l (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))
  let p : DoubleCosetQuotient₃ Γ (J' ⊓ J) → DoubleCosetQuotient₃ Γ J := Quot.map id (by rintro g _ ⟨γ, hγ, u, hu, rfl⟩; exact ⟨γ, hγ, u, hu.2, rfl⟩)
  refine ⟨hi, (d.2.1.image p).subset fun c hc => ⟨Quot.mk _ (Quot.out c), ?_, Quot.out_eq c⟩, hs⟩
  simp only [Set.mem_ofPred_eq]; rwa [key _ d.1]

theorem indep {V ι σ : Type} [AddCommGroup V] [Module Om V] (T : σ → V →ₗ[Om] V) (la : ι → σ → Om) (μ : σ → Om) (s : Finset ι) :
    ∀ (u : V) (f : ι → V), (∀ j, T j u = μ j • u) → (∀ i ∈ s, la i ≠ μ ∧ ∀ j, T j (f i) = la i j • f i) → u = ∑ i ∈ s, f i → u = 0 := by
  induction s using Finset.induction_on with
  | empty => intro u f _ _ h; simpa using h
  | insert a s ha ih =>
    intro u f hu hf h
    obtain ⟨h1, h2⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
    have := ih ((μ j - la a j) • u) (fun i => (la i j - la a j) • f i) (fun j' => by rw [map_smul, hu, smul_comm])
      (fun i hi => ⟨(hf i (Finset.mem_insert_of_mem hi)).1, fun j' => by rw [map_smul, (hf i (Finset.mem_insert_of_mem hi)).2, smul_comm]⟩) (by
        rw [sub_smul, ← hu, h, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha, h2, sub_self, zero_add]
        exact Finset.sum_congr rfl fun i hi => by rw [(hf i (Finset.mem_insert_of_mem hi)).2, sub_smul])
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hj.symm)

theorem indep_part {V ι σ : Type} [AddCommGroup V] [Module Om V] [Fintype ι] (T : σ → V →ₗ[Om] V) (la : ι → σ → Om) (μ : σ → Om) (f : ι → V)
    (hf : ∀ i j, T j (f i) = la i j • f i) (L : V →ₗ[Om] V) (hL : ∀ i j, T j (L (f i)) = L (T j (f i))) (h : L (∑ i, f i) = 0) :
    L (∑ i with la i = μ, f i) = 0 := by
  refine indep T la μ (Finset.univ.filter fun i => ¬ la i = μ) _ (fun i => -L (f i)) (fun j => ?_) (fun i hi => ⟨(Finset.mem_filter.mp hi).2, fun j => ?_⟩) ?_
  · rw [map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hL, hf, map_smul, (Finset.mem_filter.mp hi).2]
  · rw [map_neg, hL, hf, map_smul, smul_neg]
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => la i = μ), map_add] at h
    rw [Finset.sum_neg_distrib, ← map_sum]; exact eq_neg_of_add_eq_zero_left h

theorem per_sum (s : ℤ → Om) (e : ℕ) (h : ∀ d, s (d + e) = s d) (m : ℕ) :
    ∑ d ∈ Finset.range (e * m), s d = m * ∑ d ∈ Finset.range e, s d := by
  have h2 : ∀ (m : ℕ) (d : ℤ), s (e * m + d) = s d := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro d; rw [← h d, ← ih (d + e)]; congr 1; push_cast; ring
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, Finset.sum_range_add, ih]; push_cast; simp only [h2]; ring
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
