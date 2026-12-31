import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.PolynomialTranslations

open Filter Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E.TN
open AbcFoundations HeightLimitLattices Classical JetModuleSystems
open JetTheory (NameSampleSpace Ren coord iv nm Loc pr variableMap₂ FunOf Renaming.varMove_eq_of_disjoint pair CoordinateRestriction₂)
open JetTheory.FiniteVariables MvPolynomial
variable {σ Γ V : Type} {g g' r : Ren} {I J : Finset Name} {β e : σ → ℕ}
theorem rn_iff {g : Equiv.Perm NameSampleSpace} : Renaming g I ↔ (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n :=
  and_congr (forall_congr' fun _ => funext_iff.trans Subtype.forall) (forall₂_congr fun _ _ => imp_congr (funext_iff.trans Subtype.forall) (funext_iff.trans Subtype.forall))
theorem off_symm {p : Name → Prop} : (∀ ω a, p a → g.1.symm ω a = ω a) ↔ ∀ ω a, p a → g.1 ω a = ω a :=
  ⟨fun h ω a m => by rw [← h (g.1 ω) a m, Equiv.symm_apply_apply], fun h ω a m => by rw [← h (g.1.symm ω) a m, Equiv.apply_symm_apply]⟩
theorem co_eq {β l : ℕ} {ω ω' : NameSampleSpace} (h : ω (nm β l) = ω' (nm β l)) : coord β l ω = coord β l ω' := by simp only [coord, h]
theorem ext (two : ∀ y, 2 ≤ β y) (a : ∀ ω n, (∀ y, n ≠ nm (β y) (e y)) → g.1 ω n = ω n) (a' : ∀ ω n, (∀ y, n ≠ nm (β y) (e y)) → g'.1 ω n = ω n)
    (h : ∀ ω y, variableMap₂ g (coord (β y) (e y)) ω = variableMap₂ g' (coord (β y) (e y)) ω) : g = g' :=
  inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => show g.1.symm ω n = g'.1.symm ω n by
    by_cases m : ∃ y, n = nm (β y) (e y)
    · obtain ⟨y, rfl⟩ := m
      exact coord_inj (two y) (h ω y)
    · rw [off_symm.2 a _ _ (not_exists.1 m), off_symm.2 a' _ _ (not_exists.1 m)]))
theorem rn_of (two : ∀ y, 2 ≤ β y) (m : ∀ y, nm (β y) (e y) ∈ I) (a : ∀ ω n, (∀ y, n ≠ nm (β y) (e y)) → g.1 ω n = ω n)
    (h : ∀ ω ω' : NameSampleSpace, (∀ n ∈ I, ω n = ω' n) → ∀ y, variableMap₂ g (coord (β y) (e y)) ω = variableMap₂ g (coord (β y) (e y)) ω') : Renaming g.1 I :=
  Renaming.inv (g := g.1⁻¹) (rn_iff.2 ⟨fun ω n k => off_symm.2 a _ _ fun y z => k (z ▸ m y), fun ω ω' z n k => show g.1.symm ω n = g.1.symm ω' n by
    by_cases m : ∃ y, n = nm (β y) (e y)
    · obtain ⟨y, rfl⟩ := m
      exact coord_inj (two y) (h ω ω' z y)
    · rw [off_symm.2 a _ _ (not_exists.1 m), off_symm.2 a _ _ (not_exists.1 m), z n k]⟩)
theorem ex_eq [Fintype σ] (two : ∀ y, 2 ≤ β y) (i : Function.Injective fun y => nm (β y) (e y)) {Y : NameSampleSpace → Γ} (d : DependsOn Y (J : Set Name))
    (o : ∀ y, nm (β y) (e y) ∉ J) (f : Γ → Equiv.Perm (∀ y, ZMod (β y))) : ∃ g : Ren, (∀ ω a, (∀ y, a ≠ nm (β y) (e y)) → g.1 ω a = ω a) ∧
      ∀ ω y, variableMap₂ g (coord (β y) (e y)) ω = f (Y ω) (fun y => coord (β y) (e y) ω) y := by
  have : ∀ y, NeZero (β y) := fun y => ⟨by have := two y; omega⟩
  let I := Finset.univ.image fun y => nm (β y) (e y)
  have dX : DependsOn (fun ω y => coord (β y) (e y) ω) (I : Set Name) := fun _ _ z => funext fun y =>
    co_eq (z _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y))))
  obtain ⟨g, r, a, b⟩ := U.shear_on (I := I ∪ J) (U.unif_coords two i) (JetTheory.indep_of_disjoint dX (dependsOn_coordinateRestriction₃ J)
    (Finset.disjoint_left.2 fun a h => let ⟨y, _, z⟩ := Finset.mem_image.1 h; z ▸ o y)) (dX.mono (by simp)) ((dependsOn_coordinateRestriction₃ J).mono (by simp)) fun z => f (Y (extend J z))
  simp only [apply_extend_coordinateRestriction d] at a
  refine ⟨g, off_symm.1 fun ω n h => ?_, fun ω y => congrFun₂ a ω y⟩
  by_cases j : n ∈ J
  · exact congrFun (congrFun b ω) ⟨n, j⟩
  · exact (rn_iff.1 r.inv).1 ω n (by simpa [I, j] using fun y => (h y).symm)
theorem conj (a : Renaming r.1 I) (k : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n) (ω) : ∀ n ∈ I, (r⁻¹ * g * r).1 ω n = ω n := fun n m =>
  ((rn_iff.1 a.inv).2 _ _ (k (r.1 ω)) n m).trans (congrFun (r.1.symm_apply_apply ω) n)
theorem dependsOn_rename_union (a : Renaming g.1 I) {Y : NameSampleSpace → Γ} (d : DependsOn Y (J : Set Name)) : DependsOn (variableMap₂ g Y) ((I ∪ J : Finset Name) : Set Name) := fun ω ω' z =>
  d fun n m => if k : n ∈ I then (rn_iff.1 a.inv).2 _ _ (fun n m => z n (by simp [m])) n k else
    ((rn_iff.1 a.inv).1 _ n k).trans ((z n (by simp [Finset.mem_coe.1 m])).trans ((rn_iff.1 a.inv).1 _ n k).symm)
def Add (β e : σ → ℕ) (R : NameSampleSpace → σ → ℤ) (g : Ren) : Prop := (∀ ω a, (∀ y, a ≠ nm (β y) (e y)) → g.1 ω a = ω a) ∧
  ∀ ω y, variableMap₂ g (coord (β y) (e y)) ω = coord (β y) (e y) ω + R ω y
variable {R R' : NameSampleSpace → σ → ℤ}
theorem Add.uniq (two : ∀ y, 2 ≤ β y) (a : Add β e R g) (a' : Add β e R g') : g = g' := ext two a.1 a'.1 fun ω y => (a.2 ω y).trans (a'.2 ω y).symm
theorem Add.mul (a : Add β e R g) (a' : Add β e R' g') (d : DependsOn R' (J : Set Name)) (o : ∀ y, nm (β y) (e y) ∉ J) : Add β e (R + R') (g * g') :=
  ⟨fun ω n h => (a.1 _ n h).trans (a'.1 _ n h), fun ω y => (a'.2 (g.1.symm ω) y).trans (by
    rw [d (y := ω) fun n m => off_symm.2 a.1 _ _ fun y z => o y (z ▸ m), Pi.add_apply, Pi.add_apply, Int.cast_add, ← add_assoc, ← a.2]; rfl)⟩
theorem Add.conj (a : Add β e R g) (k : Renaming r.1 J) (o : ∀ y, nm (β y) (e y) ∉ J) : Add β e (variableMap₂ r R) (r * g * r⁻¹) :=
  ⟨fun ω n h => if m : n ∈ J then ((rn_iff.1 k).2 _ _ (fun n m => a.1 (r.1.symm ω) n fun y z => o y (z ▸ m)) n m).trans (congrFun (r.1.apply_symm_apply ω) n)
    else ((rn_iff.1 k).1 _ n m).trans ((a.1 _ n h).trans ((rn_iff.1 k.inv).1 _ n m)), fun ω y =>
    (co_eq ((rn_iff.1 k).1 _ _ (o y))).trans ((a.2 (r.1.symm ω) y).trans (congrArg (· + _) (co_eq ((rn_iff.1 k.inv).1 _ _ (o y)))))⟩
theorem Add.pr [Fintype σ] (two : ∀ y, 2 ≤ β y) (a : Add β e R g) {D : ℕ} (p : 0 < D) (h : ∀ ω y, |R ω y| * D ≤ β y) :
    pr (fun ω => ∃ y, variableMap₂ g (iv (coord (β y) (e y))) ω ≠ iv (coord (β y) (e y)) ω + R ω y) ≤ card σ * (2 / D) := by
  refine (U.parts_lemma120 _).trans ((Finset.sum_le_card_nsmul _ _ (2 / D : ℝ) fun y _ => le_trans (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => ?_)
    (edge (l := e y) (W := fun ω => iv (coord (β y) (e y)) ω + R ω y) (two y) p fun ω => by simpa using h ω y)).trans_eq (by simp))
  have : NeZero (β y) := ⟨by have := two y; omega⟩
  rw [← Int.emod_eq_of_lt z.1 z.2, ← ZMod.val_intCast]
  exact congrArg (fun x : ZMod _ => (x.val : ℤ)) ((a.2 ω y).trans (by simp [iv]))
theorem exists_renaming_swap_coord [Fintype σ] {m : ℕ} (two : 2 ≤ m) (e : ℕ × σ ↪ ℕ) (i i' : ℕ) : ∃ g : Ren, (∀ ω a, (∀ p, a ≠ nm m (e (i, p)) ∧ a ≠ nm m (e (i', p))) → g.1 ω a = ω a) ∧
    ∀ a p, variableMap₂ g (coord m (e (a, p))) = coord m (e (Equiv.swap i i' a, p)) := by
  let s : Equiv.Perm ({i, i'} : Finset ℕ) := .swap ⟨i, by simp⟩ ⟨i', by simp⟩
  obtain ⟨g, a, b⟩ := ex_eq (σ := ({i, i'} : Finset ℕ) × σ) (β := fun _ => m) (e := fun y => e (y.1, y.2)) (J := ∅) (Y := fun _ => ()) (fun _ => two)
    (fun y y' z => by simpa [Prod.ext_iff] using e.injective (congrArg Prod.snd z)) (fun _ _ _ => rfl) (by simp) fun _ => (s.prodCongr (.refl σ)).arrowCongr (.refl _)
  refine ⟨g, fun ω n h => a ω n (by simpa [forall_and] using h), fun n p => funext fun ω => ?_⟩
  by_cases k : n ∈ ({i, i'} : Finset ℕ)
  · refine (b ω (⟨n, k⟩, p)).trans ?_
    simp [s, Subtype.val_injective.map_swap]
  · rw [Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]
    exact co_eq (off_symm.2 a _ _ fun y z => k ((show n = y.1 from congrArg Prod.fst (e.injective (congrArg Prod.snd z))) ▸ y.1.2))
theorem ex_new [Fintype σ] (e : ℕ × σ ↪ ℕ) (j B : ℕ) : ∃ e' : ℕ × σ ↪ ℕ, (∀ i p, B < e' (2 * i + 1, p)) ∧ ∀ i ≤ j, ∀ p, e' (2 * i, p) = e (i, p) := by
  let M := (Finset.range (j + 1) ×ˢ Finset.univ).sup e
  have l : ∀ y : ℕ × σ, y.1 ≤ j → e y ≤ M := fun y h => Finset.le_sup (by simp; omega)
  refine ⟨⟨fun y => if y.1 % 2 = 0 ∧ y.1 / 2 ≤ j then e (y.1 / 2, y.2) else B + M + 1 + e y, fun y y' z => ?_⟩, fun i p => lt_of_lt_of_eq (by omega) (if_neg (by omega)).symm, fun i h p =>
    (if_pos (by omega)).trans (by simp)⟩
  · dsimp only at z
    split_ifs at z with a a' a'
    · have := Prod.ext_iff.1 (e.injective z)
      exact Prod.ext (by omega) this.2
    · have := l (_, y.2) a.2; omega
    · have := l (_, y'.2) a'.2; omega
    · exact e.injective (by omega)
theorem ex_near [Fintype σ] (two : ∀ y, 2 ≤ β y) (i : e.Injective) (m : ∀ y, nm (β y) (e y) ∈ I) {W : (σ → ℤ) → σ → ℤ} (w : W.Injective) {D : ℕ} (p : 0 < D)
    (h : ∀ X : σ → ℤ, (∀ y, |X y| ≤ β y) → ∀ y, |W X y - X y| * D ≤ β y) {X : NameSampleSpace → σ → ℤ} (hX : X = fun ω y => iv (coord (β y) (e y)) ω) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => variableMap₂ g X ω ≠ W (X ω)) ≤ card σ * (2 / D) := by
  have : ∀ y, NeZero (β y) := fun y => ⟨by have := two y; omega⟩
  have v : ∀ y (x : ℤ), 0 ≤ x ∧ x < β y → ((x : ZMod (β y)).val : ℤ) = x := fun y x z => by rw [ZMod.val_intCast, Int.emod_eq_of_lt z.1 z.2]
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (α := {X : ∀ y, ZMod (β y) // ∀ y, 0 ≤ W (fun y => (X y).val) y ∧ W (fun y => (X y).val) y < β y})
    (f := Subtype.val) (g := fun X y => W (fun y => (X.1 y).val) y) Subtype.val_injective fun X X' z => Subtype.ext (funext fun y => ZMod.val_injective _
      (Int.ofNat_inj.1 (congrFun (w (funext fun y => (v _ _ (X.2 y)).symm.trans ((congrArg (fun x : ZMod _ => (x.val : ℤ)) (congrFun z y)).trans
        (v _ _ (X'.2 y)))) : (fun y => ((X.1 y).val : ℤ)) = fun y => ((X'.1 y).val : ℤ)) y)))
  obtain ⟨g, a, b⟩ := ex_eq (J := ∅) (Y := fun _ => ()) two (fun _ _ z => i (congrArg Prod.snd z)) (fun _ _ _ => rfl) (by simp) fun _ => f
  refine ⟨g, rn_of two m a fun ω ω' z y => by rw [b, b, funext fun y => co_eq (z _ (m y))], (JetTheory.Vars.prob_mono₄ (B := fun ω => ∃ y,
    ¬(0 ≤ W (X ω) y ∧ W (X ω) y < β y)) fun ω => not_imp_comm.1 fun z => ?_).trans ((U.parts_lemma120 _).trans ((Finset.sum_le_card_nsmul _ _ (2 / D : ℝ) fun y _ =>
      edge (l := e y) (two y) p fun ω => hX ▸ h _ (fun y => abs_intValue_coord_le (NeZero.pos _) _) y).trans_eq (by simp)))⟩
  simp only [not_exists, not_not] at z
  subst hX
  exact funext fun y => (congrArg (fun x : ZMod _ => (x.val : ℤ)) ((b ω y).trans (congrFun (hf ⟨_, z⟩) y))).trans (v y _ (z y))
theorem pol_eq [Fintype V] {K : ℕ} {G : σ → MvPolynomial V ℤ} (h : ∀ p u, (G p).degreeOf u ≤ K) : U.pol (K := K) (fun y => (G y.1).coeff (mon y.2)) = G :=
  funext fun p => by simpa only [U.pol] using eq_pol (h p)
theorem ex_tw [Fintype σ] [Fintype V] {K Q M : ℕ} {e : U.Bk σ V K → ℕ} (i : e.Injective) (KQ : K < Q) (hK : card V + 2 + M ≤ K) {s : V → ℕ} (hs : ∀ u, s u ≤ Q)
    (m : ∀ y, nm (U.blockSide Q y) (e y) ∈ I) : ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => variableMap₂ g (fun ω => U.pol fun y => iv (coord (U.blockSide Q y) (e y)) ω) ω ≠
      fun p => polynomialTranslation₂ s (U.pol (fun y => iv (coord (U.blockSide Q y) (e y)) ω) p)) ≤ card (U.Bk σ V K) * (2 / (Q ^ M : ℕ)) := by
  obtain ⟨W, w, b⟩ : ∃ W : (U.Bk σ V K → ℤ) → U.Bk σ V K → ℤ, (∀ X, U.pol (W X) = fun p => polynomialTranslation₂ s (U.pol X p)) ∧
      ∀ X : U.Bk σ V K → ℤ, (∀ y, |X y| ≤ U.blockSide Q y) → ∀ y, |W X y - X y| * (Q ^ M : ℕ) ≤ U.blockSide Q y := by
    refine ⟨fun X y => (polynomialTranslation₂ s (U.pol X y.1)).coeff (mon y.2), fun X => pol_eq (G := fun p => polynomialTranslation₂ s (U.pol X p)) fun p => degreeOf_polynomialTranslation_le (U.pol_deg X p) s, fun X b y => ?_⟩
    simpa only [U.pol, U.blockSide, Nat.cast_pow] using abs_coeff_polynomialTranslation_sub_le (X := fun y' => X (y.1, y'.2)) (fun y' => b (y.1, y'.2)) KQ hK hs ((), y.2)
  obtain ⟨g, r, a⟩ := ex_near (β := U.blockSide Q) (fun y => le_trans (Nat.one_lt_pow (by omega) (by omega)) (U.pow_le_blockSide (by omega) y)) i m (W := W) (fun X X' z => funext fun y => by
    have := (w X).symm.trans (z ▸ w X')
    rw [← U.pol_coeff X y, ← U.pol_coeff X' y, polynomialTranslation_injective s (a₁ := U.pol X y.1) (a₂ := U.pol X' y.1) (by simpa only using congrFun this y.1)]) (pow_pos (by omega) M) b rfl
  exact ⟨g, r, (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => by rw [← w, ← z]; rfl).trans a⟩

end TranscendenceDegreeOne.E.TN
