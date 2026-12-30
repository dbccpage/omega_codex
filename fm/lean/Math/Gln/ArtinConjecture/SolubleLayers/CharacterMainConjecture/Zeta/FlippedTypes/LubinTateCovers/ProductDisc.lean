import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
noncomputable section
namespace ArtinSoluble.C.Rec.FamProd
open Filter Topology Function Disc

variable {p : ℕ} [Fact p.Prime] {ι d : Type} {δ Y V : ι → Type}

def disc (E : ∀ i, Disc p (δ i) (Y i)) (ε : d ≃ Σ i, δ i) : Disc p d (∀ i, Y i) where
  T x a := (E (ε a).1).T (x _) (ε a).2
  inj x y h := funext fun i => (E i).inj (funext fun k => (ε.surjective.forall (p := fun s => (E s.1).T (x _) s.2 = (E s.1).T (y _) s.2)).mpr (congrFun h) ⟨i, k⟩)
  lt _ _ := (E _).lt _ _
  surj t h := by
    choose x e using fun i => (E i).surj (fun k => t (ε.symm ⟨i, k⟩)) fun _ => h _
    exact ⟨x, by simp [e]⟩

def poles (ε : d ≃ Σ i, δ i) : (∀ i, Pole p (δ i)) ≃ Pole p d where
  toFun a := ⟨fun x => (a (ε x).1).e (ε x).2, fun _ => (a _).pos _⟩
  invFun a i := ⟨fun k => a.e (ε.symm ⟨i, k⟩), fun _ => a.pos _⟩
  left_inv a := funext fun i => Pole.ext (funext fun k => congrArg (fun s => (a s.1).e s.2) (ε.apply_symm_apply ⟨i, k⟩))
  right_inv a := Pole.ext (by simp)

variable [Fintype ι] [Fintype d] [DecidableEq d] [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] [∀ i, TopologicalSpace (V i)]
  {E : ∀ i, Disc p (δ i) (Y i)} (ε : d ≃ Σ i, δ i) {f : ∀ i, δ i → Y i → ℂ_[p]} {v : ∀ i, V i → Y i} {Ψ : ∀ i, V i → ℂ_[p]} {u w : ∀ i, Y i → ℂ_[p]}

theorem T_eq (x : ∀ i, Y i) (i k) : (E i).T (x i) k = (disc E ε).T x (ε.symm ⟨i, k⟩) :=
  congrArg (fun s => (E s.1).T (x _) s.2) (ε.apply_symm_apply ⟨i, k⟩).symm

theorem isMor (R i) : (disc E ε).IsMor (E i) R (· i) := L.Loc.LocalModelAction.isMor_of_coordinates_eq (T_eq ε · i)

theorem rad_le {x ρ} : (disc E ε).rad x ≤ ρ ↔ 0 ≤ ρ ∧ ∀ i, (E i).rad (x i) ≤ ρ := by
  simp +contextual [ReciprocityFractions.rad_le, ε.symm.surjective.forall, Sigma.forall, ← T_eq]

theorem zeros (h : ∀ i, (E i).IsZeros (f i) (v i)) : (disc E ε).IsZeros (fun a x => f _ (ε a).2 (x _)) fun (c : ∀ i, V i) i => v i (c i) where
  mem _ := (isMor ε _ _).comp_mem ((h _).mem _)
  zero _ _ := (h _).zero _ _
  inj _ _ e := funext fun i => (h i).inj (congrFun e i)
  cont _ b := ((h _).cont _ b).comp (continuous_apply _)
  proper ρ l := by
    by_cases e : 0 ≤ ρ <;> simp [rad_le, e]
    exact isCompact_pi_infinite fun i => (h i).proper ρ l
  near ρ l U b t := by
    choose a e using fun i => (h i).near ρ l (U.map fun x : ∀ i, Y i => x i) (b.mono fun x e => ((rad_le ε).mp e).2 i)
      fun k => (ε.surjective.forall (p := fun s => Tendsto (fun x : ∀ i, Y i => f s.1 s.2 (x _)) U (𝓝 0))).mpr t ⟨i, k⟩
    exact ⟨a, fun i => e _ (ε i).2⟩

theorem ok (h : ∀ i, (E i).FractionHypotheses (f i) (v i) (Ψ i) (u i) (w i)) : (disc E ε).FractionHypotheses (fun a x => f _ (ε a).2 (x _)) (fun (c : ∀ i, V i) i => v i (c i))
    (fun c => ∏ i, Ψ i (c i)) (fun x => ∏ i, u i (x i)) fun x => ∏ i, w i (x i) where
  zeros := zeros ε (h · |>.zeros)
  smooth := by
    rw [← Finset.prod_fn]
    exact Finset.prod_induction _ _ (fun _ _ a b => .mul a b) (.const 1) fun i _ => (h i).smooth.comp_continuous (continuous_apply i)
  compact := .intro' (isCompact_univ_pi fun i => (h i).compact) (isClosed_set_pi fun _ _ => isClosed_tsupport _) fun c n =>
    by_contra fun e => n fun i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.mp e i (by simp))
  num := by rw [← Finset.prod_fn]; exact prod_mem fun i _ => (isMor ε _ i).comp_mem (h i).num
  den := by rw [← Finset.prod_fn]; exact prod_mem fun i _ => (isMor ε _ i).comp_mem (h i).den
  ne _ e := Finset.prod_ne_zero_iff.mpr fun i m => (h i).ne _ (Finset.prod_ne_zero_iff.mp e i m)

theorem frac_empty {X V : Type} [IsEmpty d] (D : Disc p d X) (f) (v : V → X) (a) : D.IsFrac f v 1 1 1 (.single a) := by
  have s : D.IsSys (D.pows a.e) := ⟨isEmptyElim, 0, one_pos, a, 1, le_rfl, isEmptyElim, isEmptyElim⟩
  refine ⟨1, 1, one_mem _, ⟨one_mem _, ⟨{1}, by simp [← Pi.zero_def]⟩, _, s, isEmptyElim⟩, rfl, by simp,
    isEmptyElim, by simp, _, 1, 1, s, isEmptyElim, by simp, isEmptyElim, isEmptyElim, ?_⟩
  simp [Symb.inv_pows, Div.unit_mul]

theorem frac_apply (h : ∀ i, (E i).FractionHypotheses (f i) (v i) (Ψ i) (u i) (w i)) (a) :
    (disc E ε).frac (fun a x => f _ (ε a).2 (x _)) (fun (c : ∀ i, V i) i => v i (c i)) (fun c => ∏ i, Ψ i (c i)) (fun x => ∏ i, u i (x i))
      (fun x => ∏ i, w i (x i)) (poles ε a) = ∏ i, (E i).frac (f i) (v i) (Ψ i) (u i) (w i) (a i) := by
  revert d δ Y V
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {d : Type} {δ Y V : ι → Type} [Fintype d] [DecidableEq d] [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    [∀ i, TopologicalSpace (V i)] {E : ∀ i, Disc p (δ i) (Y i)} (ε : d ≃ Σ i, δ i) {f : ∀ i, δ i → Y i → ℂ_[p]} {v : ∀ i, V i → Y i} {Ψ : ∀ i, V i → ℂ_[p]}
    {u w : ∀ i, Y i → ℂ_[p]}, (∀ i, (E i).FractionHypotheses (f i) (v i) (Ψ i) (u i) (w i)) → ∀ a,
      (disc E ε).frac (fun a x => f _ (ε a).2 (x _)) (fun (c : ∀ i, V i) i => v i (c i)) (fun c => ∏ i, Ψ i (c i)) (fun x => ∏ i, u i (x i))
        (fun x => ∏ i, w i (x i)) (poles ε a) = ∏ i, (E i).frac (f i) (v i) (Ψ i) (u i) (w i) (a i))
    ?_ ?_ ?_ ι
  on_goal 1 => intro α β _ e ih
  on_goal 3 => intro α _ ih; have := Classical.decEq α
  all_goals intro d δ Y V _ _ _ _ _ E ε f v Ψ u w h a
  · let _ := Fintype.ofEquiv β e.symm
    obtain ⟨ε, rfl⟩ : ∃ ε' : d ≃ _, ε'.trans e.sigmaCongrLeft = ε := ⟨ε.trans e.sigmaCongrLeft.symm, by simp [Equiv.trans_assoc]⟩
    rw [(ok _ h).frac_eq (by
      simp only [← e.prod_comp]
      exact FProd.isFrac_rename (e := .refl d) (φ := fun (x : ∀ i, Y i) i => x (e i)) (s := fun (x : ∀ i, V i) i => x (e i)) (hα := (ok ε fun i => h (e i)).isFrac)
        (by intros; rfl) (by rfl)), ← e.prod_comp]
    exact ih ε (fun i => h (e i)) fun i => a (e i)
  · have : IsEmpty d := ⟨fun a => (ε a).1.elim⟩
    rw [(ok ε h).frac_eq (frac_empty _ _ _ (poles ε a))]
    simp [M.single_apply]
  · let e : δ none ⊕ (Σ i, δ (some i)) ≃ Σ i, δ i := ⟨Sum.elim (⟨none, ·⟩) fun s => ⟨some s.1, s.2⟩, fun | ⟨none, k⟩ => .inl k | ⟨some i, k⟩ => .inr ⟨i, k⟩,
      by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
    have h' := ok (d := Σ i, δ (some i)) (.refl _) fun i => h (some i)
    have := FProd.isFrac_rename (D := disc E ε) (e := e.trans ε.symm) (φ := fun x => (x none, fun i => x (some i))) (s := fun x : ∀ i, V i => (x none, fun i => x (some i)))
      (v' := fun c i => v i (c i)) (hα := (ReciprocityFractions.fractionHypotheses_prod (h none) h').isFrac) (by rintro x (k | k) <;> exact T_eq ε x _ _) (by rfl)
    rw [(h none).frac_prod h'] at this
    rw [Fintype.prod_option, ← ih (.refl _) fun i => h (some i)]
    generalize hα : L.Loc.LocalModelAction.renameVariables (p := p) (e.trans ε.symm) _ = α at this
    rw [(ok ε h).frac_eq (α := α) (by
      simp only [Fintype.prod_option]
      convert this using 1
      · funext a x
        change _ = Sum.elim (γ := _ → ℂ_[p]) _ _ (e.symm (ε a)) _
        rcases ε a with ⟨_ | _, _⟩ <;> rfl
      all_goals rfl), ← hα, L.Loc.LocalModelAction.rename_apply₂, M.tmul_apply]
    congr 2 <;> exact Pole.ext (funext fun k => congrArg (fun s : Σ i, δ i => (a s.1).e s.2) (ε.apply_symm_apply _))

end ArtinSoluble.C.Rec.FamProd
