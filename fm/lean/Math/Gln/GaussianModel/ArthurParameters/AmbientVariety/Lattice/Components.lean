import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Defs

noncomputable section

namespace ArthurParameters.Ambient.Pair

open RamanujanBound

open Module RamanujanBound.Lat
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {𝒯 : Kind F k n} {z w : Pair 𝒯} {A B A' B' : Lat F.O F.K n} {γ δ : SL(n, F.K)}

abbrev LiesOnComponent (z : Pair 𝒯) (B : Lat F.O F.K n) : Prop := z.Between (B.scale 1) B

theorem exists_on (z : Pair 𝒯) : ∃ B, z.LiesOnComponent B := z.isPair.between

theorem exists_stratum (z : Pair 𝒯) : ∃ A' B', ∀ A B, z.Between A B ↔ A ≤ A' ∧ B' ≤ B := by
  obtain ⟨C, a, b⟩ := z.exists_on
  obtain ⟨A', a, m⟩ := exists_maximal (P := fun A => A.extend k ≤ z.lower) a fun _ l => (map_le_map _).1 ((l.trans z.le).trans b)
  obtain ⟨B', b, m'⟩ := exists_minimal (P := fun A => z.upper ≤ A.extend k) (l := 1) b fun _ l => by simpa using z.one_le_level.trans (level_mono l)
  exact ⟨A', B', fun A B => and_congr ⟨fun l => left_eq_sup.1 (m _ (by simpa using ⟨a, l⟩) le_sup_left), fun l => ((map_le_map _).2 l).trans a⟩
    ⟨fun l => inf_eq_left.1 (m' _ (by simpa using ⟨b, l⟩) inf_le_left), fun l => b.trans ((map_le_map _).2 l)⟩⟩

def bot (z : Pair 𝒯) : Lat F.O F.K n := z.exists_stratum.choose

def top (z : Pair 𝒯) : Lat F.O F.K n := z.exists_stratum.choose_spec.choose

theorem between_iff : z.Between A B ↔ A ≤ z.bot ∧ z.top ≤ B := z.exists_stratum.choose_spec.choose_spec A B

theorem between (z : Pair 𝒯) : z.Between z.bot z.top := between_iff.2 ⟨le_rfl, le_rfl⟩

theorem Between.mono (h : z.Between A B) (a : A' ≤ A) (b : B ≤ B') : z.Between A' B' := between_iff.2 ((between_iff.1 h).imp a.trans b.trans')

theorem Between.le (h : z.Between A B) : A ≤ B := (map_le_map _).1 ((h.1.trans z.le).trans h.2)

theorem Between.level_le (h : z.Between A B) : A.level ≤ 0 := by simpa using level_mono h.1

theorem Between.le_level (h : z.Between A B) : 1 ≤ B.level := by simpa using z.one_le_level.trans (level_mono h.2)

theorem Between.on (h : z.Between A B) (l : B.scale 1 ≤ A) : z.LiesOnComponent B := h.mono l le_rfl

theorem on_top (z : Pair 𝒯) : z.LiesOnComponent z.top :=
  let ⟨_, h⟩ := z.exists_on; between_iff.2 ⟨(scale_le_scale.2 (between_iff.1 h).2).trans (between_iff.1 h).1, le_rfl⟩

theorem scale_top_le (z : Pair 𝒯) : z.top.scale 1 ≤ z.bot := (between_iff.1 z.on_top).1

theorem LiesOnComponent.scale_le (h : z.LiesOnComponent A) (h' : z.LiesOnComponent B) : A.scale 1 ≤ B := Between.le (z := z) ⟨h.1, h'.2⟩

theorem LiesOnComponent.level_mem (h : z.LiesOnComponent B) : B.level ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.2 ⟨h.le_level, by simpa using h.level_le⟩

theorem LiesOnComponent.mem_Icc (h : z.LiesOnComponent A) (h' : z.LiesOnComponent B) : B ∈ Finset.Icc (A.scale 1) (A.scale (-1)) :=
  Finset.mem_Icc.2 ⟨h.scale_le h', scale_le_iff.1 (h'.scale_le h)⟩

theorem finite_on (z : Pair 𝒯) : {B | z.LiesOnComponent B}.Finite := (Finset.finite_toSet _).subset fun _ => z.on_top.mem_Icc

@[simp] theorem between_smul : (γ • z).Between (γ • A) (γ • B) ↔ z.Between A B := by
  simp only [Between, sl_smul, extend_smul, lower_smul, upper_smul, Lat.smul_le_smul]

@[simp] theorem on_smul : (γ • z).LiesOnComponent (γ • B) ↔ z.LiesOnComponent B := by rw [LiesOnComponent, ← sl_smul_scale, between_smul]

theorem smul_between : (γ • z).Between A B ↔ z.Between (γ⁻¹ • A) (γ⁻¹ • B) := by rw [← between_smul (γ := γ⁻¹), inv_smul_smul]

theorem smul_on : (γ • z).LiesOnComponent B ↔ z.LiesOnComponent (γ⁻¹ • B) := by rw [← on_smul (γ := γ⁻¹), inv_smul_smul]

@[simp] theorem top_smul : (γ • z).top = γ • z.top :=
  le_antisymm (between_iff.1 (between_smul.2 z.between)).2 (by simpa using (sl_smul_le (γ := γ)).2 (between_iff.1 (smul_between.1 (γ • z).between)).2)

@[simp] theorem bot_smul : (γ • z).bot = γ • z.bot :=
  ge_antisymm (between_iff.1 (between_smul.2 z.between)).1 (by simpa using (sl_smul_le (γ := γ)).2 (between_iff.1 (smul_between.1 (γ • z).between)).1)

def Near (z w : Pair 𝒯) : Prop := z.Between w.bot w.top

theorem Near.refl (z : Pair 𝒯) : z.Near z := z.between

theorem Near.between (h : z.Near w) (b : w.Between A B) : z.Between A B := Between.mono h (between_iff.1 b).1 (between_iff.1 b).2

theorem Near.trans {u : Pair 𝒯} (h : z.Near w) (h' : w.Near u) : z.Near u := h.between h'

theorem near_iff : z.Near w ↔ ∀ B, w.LiesOnComponent B → z.LiesOnComponent B :=
  ⟨fun h _ => h.between, fun h => ⟨by simpa using (h (w.bot.scale (-1)) (w.between.mono (by simp) (scale_le_iff.1 w.scale_top_le))).1, (h _ w.on_top).2⟩⟩

@[simp] theorem near_smul : (γ • z).Near (γ • w) ↔ z.Near w := by simp [Near]

section
variable {Γ : Subgroup SL(n, F.K)} [IsSmallLattice Γ]

theorem eq_one_of_on (g : γ ∈ Γ) (a : z.LiesOnComponent A) (b : z.LiesOnComponent B) (a' : w.LiesOnComponent A) (b' : (γ • w).LiesOnComponent B) : γ = 1 :=
  IsSmallLattice.small γ g A <| (scale_anti (by simp : (1 + 1 : ℤ) ≤ 4)).trans <| by
    rw [← scale_scale]; exact (scale_le_scale.2 (a.scale_le b)).trans (b'.scale_le (on_smul.2 a'))

theorem Near.eq_one (h : z.Near w) (g : γ ∈ Γ) (h' : z.Near (γ • w)) : γ = 1 :=
  eq_one_of_on g (h.between w.on_top) (h'.between (on_top _)) w.on_top (on_top _)

theorem LiesOnComponent.unique (h : (γ • z).LiesOnComponent B) (h' : (δ • z).LiesOnComponent B) (g : γ ∈ Γ) (d : δ ∈ Γ) : γ = δ :=
  mul_inv_eq_one.1 (eq_one_of_on (mul_mem g (inv_mem d)) h h h' (by simpa [mul_smul]))

variable (𝒯 Γ) in
theorem exists_components : ∃ S : Finset (Lat F.O F.K n), ∀ (z : Pair 𝒯) B, z.LiesOnComponent B → ∃ γ ∈ Γ, γ • B ∈ S := by
  classical
  choose S h using IsSmallLattice.cocompact (Γ := Γ)
  exact ⟨(Finset.Icc (1 : ℤ) n).biUnion S, fun z B b => (h _ B rfl).imp fun _ g => ⟨g.1, Finset.mem_biUnion.2 ⟨_, b.level_mem, g.2⟩⟩⟩

end

end ArthurParameters.Ambient.Pair
