import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {R : Type} [CommRing R] {c m : ℕ}

theorem N_eq : D.N = 2 * D.b + 1 := rfl
theorem comp_sh {e₁ : Fin (m + 1) → Fin (n + 1)} (le : c + m ≤ k) (h : ∀ (i : Fin (m + 1)) (j : Fin (k + 1)), j.1 = c + i.1 → (e j).1 = (e₁ i).1) : e ∘ sh c = e₁ :=
  funext fun i => Fin.ext (h _ _ (Summands₂.sh_val le i))
scoped macro "legs%" : term => `(comp_sh (by (try simp only [n₃, N_eq, cond_true, cond_false]); omega) (by
  simp only [N_eq, cond_true, cond_false, vx_val, ab_val, ac_val, bc_val, swapFirstTwoBlocks_val, id, Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  intros; (try split_ifs) <;> omega))

theorem charpoly_figureMatrix_eq_mul {τ : Fin n ⊕ J → R} (sum : c + m + 1 = k) {j : Fin n} (z : τ (.inl j) = 0) (h : ∀ i, (e i).1 ≤ j.1 ↔ i.1 ≤ c) {e₁ : Fin (c + 1) → _} {e₂ : Fin (m + 1) → _}
    (s₁ : e ∘ sh 0 = e₁) (s₂ : e ∘ sh (c + 1) = e₂) (y) : (figureMatrix d ∅ e τ y).charpoly = (figureMatrix d ∅ e₁ τ y).charpoly * (figureMatrix d ∅ e₂ τ y).charpoly := by
  subst s₁ s₂
  have T : Summands₂.Tri c (figureMatrix d ∅ e τ y + 1) := fun i l a b => by
    have := dvd_mon (d := d) (τ := τ) (Q := ∅ᶜ) (q := .inl j) (i := e i) (k := e l) id (by rw [ex_inl, if_pos (by have := h i; have := h l; omega)]; exact one_pos)
    rw [z, zero_dvd_iff] at this
    rw [Matrix.add_apply, Matrix.one_apply_ne (by omega), figureMatrix_apply, this, zero_mul, add_zero]
  have s {c m} (le : c + m ≤ k) (M : Mat k R) : Summands₂.sm c m (M + 1) - 1 = Summands₂.sm c m M := by rw [sub_eq_iff_eq_add, ← Summands₂.submatrix_block_one le]; rfl
  have := T.charpoly_eq sum
  rwa [add_sub_cancel_right, s (by omega), s (by omega)] at this

theorem root_iff (h : IsFigure d Q Z e) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (q α) : IsRoot q ((z.comp (figureAlgHom O D d Q e)).comp (plainDataHom O D k)) α ↔
    (figureMatrix d ∅ e (parameters₂ ((uP O D J n).map z)) ((((uP O D J n).map z).x (frob q.1)).y - 1)).charpoly.IsRoot (α - 1) := by
  rw [IsRoot, FigureSolutions.uT_map_comp_dataP, h.map_eq, Summands₂.Q_dat, ← figureMatrix_sub h.ok h.inj, ← h.pre.charpoly_sub]; rfl

theorem spread_dvd [IsDomain R] {F : Polynomial R} (s : Spread F) (ne : F ≠ 0) {M : Mat k R} (dv : M.charpoly ∣ F) :
    ∃ a : Fin (k + 1) → R, M.charpoly = ∏ i, (.X - .C (a i)) ∧ ∀ j > 0, Injective (a · ^ j) := by
  have sp := s.1.of_dvd ne dv
  obtain ⟨m, a, e⟩ : ∃ (m : ℕ) (a : Fin m → R), M.charpoly.roots = ↑(List.ofFn a) := ⟨_, M.charpoly.roots.toList.get, by rw [List.ofFn_get, Multiset.coe_toList]⟩
  obtain rfl : k + 1 = m := by simpa [e] using sp.natDegree_eq_card_roots
  refine ⟨a, (sp.eq_prod_roots_of_monic M.charpoly_monic).trans ?_, fun j h => ?_⟩
  · rw [e, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  · have := Multiset.nodup_of_le (Multiset.map_le_map (Polynomial.roots.le_of_dvd ne dv)) (s.2 j h)
    rwa [e, Multiset.map_coe, Multiset.coe_nodup, List.map_ofFn, List.nodup_ofFn] at this

theorem s_le : Set.range (sIx D) ⊆ Q₂ D := Set.range_subset_iff.2 sIx_mem
theorem fVx (a) : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) (vx D a) := isFigure_vx ⟨_, rfl⟩ s_le
theorem fAb : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) (ab D) := isFigure_ab ⟨_, rfl⟩ s_le
theorem fAc : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) (ac D) := isFigure_ac ⟨_, rfl⟩ s_le
theorem fBc : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) (bc D) := isFigure_bc ⟨_, rfl⟩ s_le

theorem pos_A {e : Fin (k + 1) → Fin (n₃ D + 1)} (h : ∀ i, (e i).1 ≤ 2 * D.b ↔ i.1 ≤ 2 * D.b) (j : Fin k) (eq : j.1 = 2 * D.b) :
    0 < ex (d₃ D) (sIx D 0) (e j.castSucc) (e j.succ) + ex (d₃ D) (sIx D 0) (e j.succ) (e j.castSucc) := by
  simp only [sIx, Matrix.cons_val_zero, ex_inl, ← not_le, h, Fin.val_succ, Fin.val_castSucc, eq]; simp
theorem ac_le (i) : (ac D i).1 ≤ 2 * D.b ↔ i.1 ≤ 2 * D.b := by rw [ac_val]; split_ifs <;> omega

variable {μ : WildPrime D.K → ℤ} {z : U₃ O D →ₐ[O] E.Λ} (h : Shape μ z)
include h
theorem s_zero (a) : parameters₂ ((u₃ O D).map z) (sIx D a) = 0 := by rw [FigureSolutions.parameters_map]; exact (h.parameterEqZeroIff _).2 ⟨a, rfl⟩

theorem pair_sub {e : Fin (2 * D.b + 2 * D.b + 1 + 1) → _} (F : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) e) (le : ∀ i, (e i).1 ≤ 2 * D.b ↔ i.1 ≤ 2 * D.b)
    (hc : c = 0 ∨ c = 2 * D.b + 1) {a} (s : e ∘ sh c = vx D a) : (z.comp (leg O D e)).comp (subSolutionHom O D _ c _) = z.comp (leg O D (vx D a)) ∧
      ((uP O D Empty _).map (z.comp (leg O D e))).sub c _ = figureAux (d₃ D) (Q₂ D) (vx D a) ((u₃ O D).map z) := by
  have : Summands₂.Ends c (2 * D.b) (figureParam (d₃ D) (Q₂ D) e (parameters₂ ((u₃ O D).map z))) := fun j m => by
    rw [← zero_dvd_iff, ← s_zero h 0]
    exact dvd_figureParam (sIx_mem 0) (pos_A le j (by simp only [ends, Set.mem_setOf_eq] at m; omega))
  rw [← s, F.map_eq]
  exact ⟨F.comp_sub z (by omega) this, F.figure_summand (by omega) this⟩
theorem ab_fst : (z.comp (leg O D (ab D))).comp (subSolutionHom O D _ 0 _) = z.comp (leg O D (vx D 0)) := (pair_sub h fAb (fun _ => .rfl) (.inl rfl) legs%).1
theorem ab_snd : (z.comp (leg O D (ab D))).comp (subSolutionHom O D _ D.N _) = z.comp (leg O D (vx D 1)) := (pair_sub h fAb (fun _ => .rfl) (.inr rfl) legs%).1
theorem ac_fst : (z.comp (leg O D (ac D))).comp (subSolutionHom O D _ 0 _) = z.comp (leg O D (vx D 0)) := (pair_sub h fAc ac_le (.inl rfl) legs%).1
theorem ac_snd : (z.comp (leg O D (ac D))).comp (subSolutionHom O D _ D.N _) = z.comp (leg O D (vx D 2)) := (pair_sub h fAc ac_le (.inr rfl) legs%).1
theorem ac_sub : ((uP O D Empty _).map (z.comp (leg O D (ac D)))).sub D.N _ = figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z) := (pair_sub h fAc ac_le (.inr rfl) legs%).2

theorem isRoot_leg_one_or_leg_two {q α} (r : IsRoot q ((z.comp (leg O D (bc D))).comp (plainDataHom O D _)) α) :
    IsRoot q ((z.comp (leg O D (vx D 1))).comp (plainDataHom O D _)) α ∨ IsRoot q ((z.comp (leg O D (vx D 2))).comp (plainDataHom O D _)) α := by
  rw [root_iff (fVx _), root_iff (fVx _), ← Polynomial.root_mul]
  rwa [root_iff fBc, charpoly_figureMatrix_eq_mul (e := bc D) (e₁ := vx D 1) (e₂ := vx D 2) rfl (s_zero h 2) (fun _ => by simp only [bc_val]; omega) legs% legs%] at r

theorem apart {γ : D.K.G} (x : ((u₃ O D).map z).x γ = ⟨((u₃ O D).map z).r γ, 0⟩) (s : Spread (((u₃ O D).map z).charpoly (d₃ D) γ)) {e} (he : e = ab D ∨ e = ac D) :
    ∃ a : Fin (2 * D.b + 2 * D.b + 1 + 1) → E.Λ, (((uP O D Empty _).map (z.comp (leg O D e))).mat γ).charpoly = ∏ i, (.X - .C (a i)) ∧ ∀ j > 0, Injective (a · ^ j) := by
  have F : IsFigure (d₃ D) (Q₂ D) (.range (sIx D)) e := by obtain rfl | rfl := he; exacts [fAb, fAc]
  have zero := s_zero h
  rw [F.map_eq]; unfold u₃ at x s zero
  generalize (uP O D (Fin 3) (n₃ D)).map z = P at x s zero
  refine spread_dvd s (Matrix.charpoly_monic _).ne_zero ((F.charpoly_eq (P.x γ).y).dvd.trans ?_)
  rw [Pl.charpoly, ← figureMatrix_empty, x, ← parameters₂, charpoly_figureMatrix_eq_mul (e := id) (e₁ := ab D) (e₂ := vx D 2) (by unfold n₃; omega) (zero 2) (fun _ => by simp only [id]; omega) legs% legs%]
  obtain rfl | rfl := he
  · exact dvd_mul_right ..
  rw [charpoly_figureMatrix_eq_mul (e := ac D) (e₁ := vx D 0) (e₂ := vx D 2) rfl (zero 0) ac_le legs% legs%, charpoly_figureMatrix_eq_mul (e := ab D) (e₁ := vx D 0) (e₂ := vx D 1) rfl (zero 0) (fun _ => .rfl) legs% legs%]
  exact mul_dvd_mul_right (dvd_mul_right ..) _

theorem comps_C (v g) : ((figureAux (d₃ D) (Q₂ D) (vx D 2) ((u₃ O D).map z)).c v g).y =
    (epow O g.1 (μ v) : E.Λ) • (((uP O D Empty _).map (z.comp (leg O D (vx D 0)))).c v g).y := by
  rw [(fVx 0).map_eq]; ext i j
  show mon _ _ _ _ _ * z (((u₃ O D).c v g).y (vx D 2 i) (vx D 2 j)) = _ * (mon _ _ _ _ _ * z (((u₃ O D).c v g).y (vx D 0 i) (vx D 0 j)))
  rw [h.c v g 2 2, if_pos rfl, if_pos rfl, mon_vx_eq_mon_vx_zero _ 2, mul_left_comm]

theorem shape_comp_toK : Shape μ (z.comp (toK O D _ _)) := by
  have e := FigureSolutions.uP_map_comp_toK z
  have c (v g i k) : z.comp (toK O D _ _) (((u₃ O D).c v g).y i k) = z (((u₃ O D).c v g).y i k) := congrArg (fun P => (P.c v g).y i k) e
  have t : z.comp (toK O D _ _) ∘ parameters₂ (u₃ O D) = z ∘ parameters₂ (u₃ O D) := by rw [← FigureSolutions.parameters_map, ← FigureSolutions.parameters_map, e]; rfl
  refine ⟨⟨fun a u => (Ser.isLocalHom_ser (toK O D _ _)).1 _ (h.loc.1 _ u)⟩, ?_, fun q => (congrFun t q).congr_left.trans (h.parameterEqZeroIff q), by simp only [c]; exact h.c⟩
  rw [e]; exact ⟨h.flag.w, h.flag.tri, h.flag.chr⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
