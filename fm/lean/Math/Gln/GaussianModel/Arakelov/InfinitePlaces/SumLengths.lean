import Gln.GaussianModel.Arakelov.InfinitePlaces.LatticeLengths

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField 𝒪 Len mulϖ)
open Arakelov.Current (Grid half)
open Fintype (card)
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ O α : Type} [VField E] [Fintype J] [Fintype κ] [DecidableEq κ] [Fintype O] [DecidableEq O] {S : Blocks} [Nonempty S.ι]
  {𝔓 : Current.Infinite τ germs E} (𝕊 : PlaceSymmetryFamily 𝔓 J) (Q : Grid T S.locus τ) [Q.Fits] {X : RamanujanBound.Variety Qbar} [Embedded X S] {d d' : ℚ}

def Definable (G : ℚ → (J → T → E) → Prop) (M : Set (J → S.Mark)) (d : ℚ) (U : J → Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)) : Prop := ∀ j, ∀ x ∈ U j, ∃ p : Piece E T J O G M d, x ∈ p.obj 𝕊 Q j ∧ ∀ k, p.obj 𝕊 Q k ≤ U k

variable {𝕊 Q} {M : Set (J → S.Mark)} {A : Set GaussianFoundations.Site} {g : κ → X.A} {m : κ → ℕ} {U : J → Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)}

theorem Definable.map {t u} (h : Definable 𝕊 Q (Gen 𝕊 Q g m t A .univ) M d U) (k : Gen 𝕊 Q g m t A .univ (d' - d) u) :
    Definable 𝕊 Q (Gen 𝕊 Q g m t A .univ) M d' fun j => (U j).map ((LinearMap.mulLeft _ (u j)).compLeft O) := fun j _ ⟨x, i, e⟩ => by
  obtain ⟨p, i, le⟩ := h j x i
  let q : Piece E T J O (Gen 𝕊 Q g m t A .univ) M d' := { p with out := (u * p.out · ·), gen i := ⟨(p.gen i).1, fun o => ((p.gen i).2 o).imp (by simp +contextual) fun h => by simpa using k.mul h⟩ }
  have eq (j) : q.obj 𝕊 Q j = (p.obj 𝕊 Q j).map ((LinearMap.mulLeft _ (u j)).compLeft O) :=
    .trans (congrArg (Submodule.map · _) (LinearMap.ext fun _ => funext fun _ => by simp [q, mul_assoc])) (Submodule.map_comp ..)
  exact ⟨q, eq j ▸ ⟨x, i, e⟩, fun k => eq k ▸ Submodule.map_mono (le k)⟩

theorem len_iSup {ι : Type*} (X : ι → Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)) (Y) : Len (⨆ i, X i) Y = ⨆ (n) (f : Fin n → ι), Len (⨆ k, X (f k)) Y :=
  (Len.le_of_fg fun Z l g => have ⟨s, l⟩ := IsCompactElement.exists_finset_of_le_iSup (Z.fg_iff_compact.1 g) _ l
    le_iSup₂_of_le _ (s.equivFin.symm ·) (Len.mono_left (l.trans (iSup₂_le fun i m => le_iSup_of_le (s.equivFin ⟨i, m⟩) (by simp))))).antisymm (iSup₂_le fun _ f => Len.mono_left (iSup_comp_le X f))

theorem Definable.len_eq [𝕊.Even] (C : Chart Q.Λ X) (marks : ∀ k ∈ insert (fun _ _ => []) M, ∃ m, C.Sees m ∧ ∀ j, Carries (X := X) (𝕊.gal j) (𝕊.q j) m (k j)) (off : ∀ k, A ⊆ (Set.range (half k))ᶜ)
    (forms : ∀ k, g k ∈ X.deg (deg X (m k)) ∧ IsUnit (C.hom (g k))) {t : κ ⊕ Fin (card S.Var + 1) → Multiplicative ℚ≥0 →* Rˣ}
    (towers : ∀ᶠ n : ℕ in atTop, Towers A fun k => (t k (.ofAdd (n.factorial : ℚ≥0)⁻¹)).1) (fin : M.Finite) (pos : 0 < d) {c} (two : g c = algebraMap Qbar _ 2⁻¹ ∧ m c = 0) {V : α → _} :
    letI P := Definable 𝕊 Q (Gen 𝕊 Q g m (t <| .inl ·) (A ∪ .range (half 0))ᶜ .univ) M d
    P U → (∀ a, P (V a)) → (∀ j, U j ⊔ ⨆ a, V a j ≤ lattice O 𝔓 Q (𝕊.q j * d) ∧ ∃ s, mulϖ s (U j) ≤ ⨆ a, V a j) →
      ∀ j k, 𝕊.q k ^ (card Q.Λ + 1) * Len (U j) (⨆ a, V a j) = 𝕊.q j ^ (card Q.Λ + 1) * Len (U k) (⨆ a, V a k) := by
  intro u v h j k
  let P := Piece E T J O (Gen 𝕊 Q g m (t <| .inl ·) (A ∪ .range (half 0))ᶜ .univ) M d
  have deep (n : ℕ) : ∃ p : P, ∀ j, p.obj 𝕊 Q j = mulϖ (𝕊.q j * (n * Real.log 2)) (lattice O 𝔓 Q (𝕊.q j * d)) := by
    refine ⟨⟨fun _ => d, Empty.elim, Empty.elim, ⊥, 0, fun i o => if i = o then monomial 𝕊 Q g (t <| .inl ·) c n else 0, fun i => ⟨nofun, fun o => by
      split_ifs; exacts [.inr (by simpa [two] using Gen.root (m := m) (t := (t <| .inl ·)) c (Set.mem_univ (n : ℚ≥0))), .inl rfl]⟩⟩, fun j => Submodule.ext fun w => ?_⟩
    have p : 0 ≤ 𝕊.q j * (n * Real.log 2) := by positivity
    have e (w) : monomial 𝕊 Q g (t <| .inl ·) c n j * w = op (𝔓.π (𝕊.q j * (n * Real.log 2))) • 𝔓.coef (op (germs.const (t (.inl c) (.ofAdd n)))) • w := by
      rw [← (𝔓.space Q.sample).varpi ((Locus.small_varpi _).mem Locus.const_mem).1 _ p, monomial, power, mul_assoc]
      refine congrArg (fun f : τ → (S.var ℂ).A => 𝔓.act Q.sample f * _) (funext fun i => ?_)
      rw [root, two.1, Algebra.algebraMap_eq_smul_one, conjugate_smul, map_one, ← Algebra.algebraMap_eq_smul_one, ← map_pow, Locus.varpi]; congr 1; norm_cast
      rw [Nat.ceil_natCast, show -_ * _ = (τ.N i * (𝕊.q j * n) : ℕ) * -Real.log 2 by push_cast; ring, Real.exp_nat_mul]; simp [Real.exp_neg, Real.exp_log, map_ofNat]
    rw [((𝔓.tensorScalarPowerAction S.locus).within p).mem_mulϖ]
    simp only [Piece.obj, Submodule.mem_map, funext_iff (α := O), combine_apply, LinearMap.mulLeft_apply, ite_apply, Pi.zero_apply, ite_mul, zero_mul, Fintype.sum_ite_eq', e, pos, iSup_true]
    exact ⟨fun ⟨x, m, e⟩ => ⟨_, fun o t => coef_sections _ _ (m.1 o t), e⟩, fun ⟨x, m, e⟩ => ⟨_, ⟨fun o i => coef_sections (t (.inl c) (.ofAdd n))⁻¹.1 _ (m o i), nofun⟩, by
      simpa [smul_smul, ← map_mul, ← op_mul, -map_units_inv] using! e⟩⟩
  have one {β : Type} {W : β → _} (w : ∀ b, Definable 𝕊 Q (Gen 𝕊 Q g m (t <| .inl ·) (A ∪ .range (half 0))ᶜ .univ) M d (W b)) (l : ∀ j, ⨆ b, W b j ≤ lattice O 𝔓 Q (𝕊.q j * d)) (n : ℕ) :
      letI f (j) := Len (⨆ b, W b j) (mulϖ (𝕊.q j * (n * Real.log 2)) (lattice O 𝔓 Q (𝕊.q j * d))); 𝕊.q k ^ (card Q.Λ + 1) * f j = 𝕊.q j ^ (card Q.Λ + 1) * f k := by
    obtain ⟨q, e⟩ := deep n
    have sum (j) : ⨆ b, W b j = ⨆ p : {p : P // ∀ k, p.obj 𝕊 Q k ≤ ⨆ b, W b k}, p.1.obj 𝕊 Q j := le_antisymm (iSup_le fun b x m =>
      have ⟨p, m, l⟩ := w b j x m; Submodule.mem_iSup_of_mem ⟨p, (le_iSup_of_le b <| l ·)⟩ m) (iSup_le (·.2 j))
    beta_reduce; rw [sum j, sum k, len_iSup, len_iSup]; simp only [ENNReal.mul_iSup]; congr! 4 with _ f
    have := pieces_le C marks (off 0) forms towers fin (off 1) pos (Sum.elim (f · |>.1) fun _ : Unit => q) (s := ∑ j, 𝕊.q j * (n * Real.log 2)) fun j =>
      ⟨Sum.forall.2 ⟨fun i => ((f i).2 j).trans (l j), fun _ => (e j).trans_le (QuaternionForms.mulϖ_le ..)⟩, le_iSup_of_le () ((e j).ge.trans' (QuaternionForms.mulϖ_mono
        (Finset.single_le_sum (f := fun j => 𝕊.q j * (n * Real.log 2)) (fun _ _ => by positivity) (Finset.mem_univ j)) (iSup_le fun i => ((f i).2 j).trans (l j))))⟩
    simpa [e] using (this j k).antisymm (this k j)
  have side (j) : ∃ s, Locus.Embeds E (lattice O 𝔓 Q (𝕊.q j * d)) ∧ _ ∧ mulϖ s (U j ⊔ ⨆ a, V a j) ≤ ⨆ a, V a j :=
    (h j).2.imp fun _ l => ⟨embeds_lattice, (h j).1, QuaternionForms.mulϖ_sup.trans_le (sup_le l (QuaternionForms.mulϖ_le ..))⟩
  simpa using index_eq (a := 𝕊.q k ^ (card Q.Λ + 1)) (b := 𝕊.q j ^ (card Q.Λ + 1)) (p := 𝕊.q j) (q := 𝕊.q k) (side j).choose_spec (side k).choose_spec (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))
    (by simpa [iSup_option] using one (W := (Option.elim · U V)) (Option.forall.2 ⟨u, v⟩) fun j => (iSup_option _).trans_le (h j).1) (by simpa using one v (le_sup_right.trans <| h · |>.1))

end Arakelov.Arch
