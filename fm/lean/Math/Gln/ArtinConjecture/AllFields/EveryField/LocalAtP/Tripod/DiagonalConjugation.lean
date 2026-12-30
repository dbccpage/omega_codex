import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {R : Type} [CommRing R]

theorem mat_mul (ok : d.Ok) (t : Fin n → R) (l x y) :
    figureMatrix d ∅ id (Sum.elim t l) (scaledMul d t l x y) = figureMatrix d ∅ id (Sum.elim t l) x * figureMatrix d ∅ id (Sum.elim t l) y := by
  simp only [figureMatrix_empty, ok.scale_mul, toMat_orderMul]
theorem mat_chain (t : Fin n → R) (l : Empty → R) (y) : figureMatrix 0 ∅ id (Sum.elim t l) y = toMat t y := by
  rw [figureMatrix_empty]; congr 1; ext; simp [scale]

theorem hk_id_eq_dataP : hk O D (0 : Exp Empty n) id = plainDataHom O D n := by
  refine congrArg (Dat.hom O) ?_
  generalize uP O D Empty n = P
  refine Dat.ext rfl rfl (funext₂ fun v i => ?_) ?_ <;> simp only [dat, parameters₂, mat_chain]
  · rw [(Summands₂.mon_charpoly _).mod_eq (r := poly (P.η v)) 0 (fun _ => Summands₂.coeff_poly_of_lt _) (by rw [mul_zero, add_zero]), Summands₂.coeff_poly]; rfl
  · rfl

theorem dat_ext {R : ArtinLocalAlgebra E.κ} {x y : Tay E (𝕋 O D.K n) R} (_ : IsLocalHom x.pt) (h : (uT O D.K n).map x.f = (uT O D.K n).map y.f) : x = y := by
  have h (i) : x.f (Ser.X O i) = y.f (Ser.X O i) := by simpa only [Rep.dat_co_map, uT, Rep.dat_co_of] using congrArg (Dat.co · i) h
  obtain ⟨M, fg, m⟩ := x.fin
  exact (Tay.existsUnique x.pt (a := fun i => x.f (Ser.X O i)) (fun _ => x.res _) (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => m _)))).unique
    ⟨rfl, fun _ => rfl⟩ ⟨(Ser.hom_ext _ _ fun i => FaithfulSMul.algebraMap_injective E.Λ E.κ (by rw [← x.res, h, y.res])).symm, fun i => (h i).symm⟩

theorem local_comp {σ σ' : Type} [IsCNL O] [Algebra O R] {f : Ser O σ →ₐ[O] R} (l : IsLocalHom f) (g : Ser O σ' →ₐ[O] Ser O σ) : IsLocalHom (f.comp g) :=
  ⟨fun a u => (Ser.isLocalHom_ser g).1 _ (l.1 (g a) u)⟩

variable {J' J₀ : Type} [Fintype J'] {d' : Exp J' n}
open Matrix in
theorem move_sol {Λ : Type} [CommRing Λ] [Algebra Λ R] (ok : d.Ok) (ok' : d'.Ok) {P : Pl D J n R} (s : IsPlainSolution d D.K.G Λ S P) (u : P.Units d) (fl : Flagged 1 P.toLoc)
    (t : Fin n → R) (l : J' → R) (un : ∀ q, IsUnit (Sum.elim t l q)) (g g' : Fin (n + 1) → R) (inv : ∀ i, g' i * g i = 1) : ∃ F : Mat n R → Mat n R,
    (∀ y i j, figureMatrix d' ∅ id (Sum.elim t l) (F y) i j = g i * figureMatrix d ∅ id (parameters₂ P) y i j * g' j) ∧ IsPlainSolution d' D.K.G Λ S (P.push F id t l P.η) ∧
      Flagged 1 (P.push F id t l P.η).toLoc ∧ dat d' id (P.push F id t l P.η) = dat d id P := by
  have W (i j) : IsUnit (mon d' ∅ᶜ (Sum.elim t l) i j) := IsUnit.prod_iff.2 fun q _ => (un q).pow _
  choose c hc using fun i j => (W i j).dvd (a := g i * mon d ∅ᶜ (parameters₂ P) i j * g' j)
  obtain ⟨F, hF⟩ : ∃ F : Mat n R →ₗ[R] Mat n R, ∀ y i j, F y i j = c i j * y i j :=
    ⟨⟨⟨(Matrix.of c ⊙ ·), fun _ _ => hadamard_add ..⟩, fun _ _ => hadamard_smul ..⟩, fun _ _ _ => rfl⟩
  have key (y i j) : figureMatrix d' ∅ id (Sum.elim t l) (F y) i j = g i * figureMatrix d ∅ id (parameters₂ P) y i j * g' j := by
    simp only [figureMatrix_apply, id, hF]; linear_combination -y i j * hc i j
  have K (y) : figureMatrix d' ∅ id (Sum.elim t l) (F y) = diagonal g * figureMatrix d ∅ id (parameters₂ P) y * diagonal g' := by ext; simp [key]
  have I (y : Mat n R) : diagonal g' * (diagonal g * y) = y := by simp [← mul_assoc, inv]
  have dg (y i) : F y i i = y i i := by
    have := key y i i; simp only [figureMatrix_apply, id, mon_self ok, mon_self ok'] at this; linear_combination this + y i i * inv i
  have one : F 1 = 1 := by
    ext i j; obtain rfl | h := eq_or_ne i j
    · exact dg ..
    · rw [hF, one_apply_ne h, mul_zero]
  have mul (x y) : F (scaledMul d P.t P.l x y) = scaledMul d' t l (F x) (F y) := by
    suffices figureMatrix d' ∅ id (Sum.elim t l) (F (scaledMul d P.t P.l x y)) = figureMatrix d' ∅ id (Sum.elim t l) (scaledMul d' t l (F x) (F y)) from
      Matrix.ext fun i j => (W i j).mul_left_cancel (congrFun₂ this i j)
    simp only [mat_mul ok', K, parameters₂, mat_mul ok, mul_assoc, I]
  refine ⟨F, key, s.push ok ok' u F id one mul (fun g a b => (b (D.K.le a)).elim) (fun v => ?_) fun _ => id,
    ⟨fl.w, fun v g i k o => (hF ..).trans (mul_eq_zero_of_right _ (fl.tri v g i k o)), fun v g i => (dg ..).trans (fl.chr v g i)⟩, ?_⟩
  · have pow (y i) : F ((scaledMul d P.t P.l y)^[i] 1) = (scaledMul d' t l (F y))^[i] 1 := by
      induction i with
      | zero => exact one
      | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', mul, ih]
    simp only [s.chart, map_add, map_sum, map_smul, pow, map_sub, one]
  have cp (g) : (figureMatrix d' ∅ id (parameters₂ (P.push F id t l P.η)) ((P.push F id t l P.η).x g).y - 1).charpoly = (figureMatrix d ∅ id (parameters₂ P) (P.x g).y - 1).charpoly := by
    show (figureMatrix d' ∅ id (Sum.elim t l) (F _) - 1).charpoly = _
    rw [figureMatrix_sub ok injective_id, figureMatrix_sub ok' injective_id, show F (P.x g).y - 1 = F ((P.x g).y - 1) by rw [map_sub, one], K, charpoly_mul_comm, I]
  simp only [dat, cp]; rfl

theorem move (ok : d.Ok) (ok' : d'.Ok) {R : ArtinLocalAlgebra E.κ} (x : Tay E (PlainUniversalRing O D J n) R) (loc : IsLocalHom x.pt) (mem : fl O S d ∅ 1 ≤ x.ker)
    (z : PlainUniversalRing O D J' n →ₐ[O] E.Λ) (loc' : IsLocalHom z) {P : Pl D J₀ k E.Λ} {f f' e t t' l l' η} (h : (uP O D J n).map x.pt = P.push f e t l η)
    (h' : (uP O D J' n).map z = P.push f' e t' l' η) (ne : ∀ q, Sum.elim t' l' q ≠ 0) (m : Mat k E.Λ → Mat n E.Λ) (a a' : Fin (n + 1) → E.Λ)
    (na : ∀ i, a i ≠ 0) (na' : ∀ i, a' i ≠ 0) (c : ∀ y i j, figureMatrix d ∅ id (Sum.elim t l) (f y) i j * a j = a i * m y i j)
    (c' : ∀ y i j, figureMatrix d' ∅ id (Sum.elim t' l') (f' y) i j * a' j = a' i * m y i j) :
    ∃ x' : Tay E (PlainUniversalRing O D J' n) R, x'.pt = z ∧ fl O S d' ∅ 1 ≤ x'.ker ∧ (∀ q, x'.f (parameters₂ (uP O D J' n) q) = algebraMap _ _ (z (parameters₂ (uP O D J' n) q))) ∧
      x'.comp (hk O D d' id) = x.comp (hk O D d id) := by
  have st : Std D d D.K.G := ⟨ok, .inl rfl⟩
  have st' : Std D d' D.K.G := ⟨ok', .inl rfl⟩
  obtain ⟨s, -, flag⟩ := (fl_le_ker_iff x.f).1 mem
  have N {a : E.Λ} (n : a ≠ 0) : algebraMap _ E.κ a ≠ 0 := by simpa using n
  obtain ⟨F, key, sol, flag, dt⟩ := move_sol ok ok' ((st.jet_iff x).1 s) ((ok.units Pl.uP_mem').map x.f.toRingHom) flag (algebraMap _ _ ∘ t') (algebraMap _ _ ∘ l')
    (fun q => by rw [← Sum.comp_elim]; exact (N (ne q)).isUnit.map (algebraMap E.κ R))
    (fun i => algebraMap E.κ R (algebraMap _ _ (a' i) / algebraMap _ _ (a i))) (fun i => algebraMap E.κ R (algebraMap _ _ (a i) / algebraMap _ _ (a' i)))
    fun i => by rw [← map_mul, div_mul_div_cancel₀ (N (na' i)), div_self (N (na i)), map_one]
  have r : x.sol.map R.r = (P.push f e t l η).map (algebraMap _ _) := h ▸ congrArg (Pl.map · (uP O D J n)) (funext x.res)
  obtain ⟨x', ⟨rfl, eq⟩, -⟩ := st'.exists_jet z sol <| by
    rw [h']; clear sol flag dt; generalize x.sol = X at r key
    have K {y y₀} (e : y.map R.r = (f y₀).map (algebraMap _ _)) : (F y).map R.r = (f' y₀).map (algebraMap _ _) := by
      have e₁ : (figureMatrix d ∅ id (parameters₂ X) y).map R.r.toRingHom = (figureMatrix d ∅ id (Sum.elim t l) (f y₀)).map (algebraMap _ _) := by
        rw [map_figureMatrix, map_figureMatrix]; refine congrArg₂ _ ?_ e
        exact (FigureSolutions.parameters_map _).symm.trans ((congrArg parameters₂ r).trans (FigureSolutions.parameters_map _))
      ext i j
      have k := congrArg R.r (key y i j)
      have c := congrArg (algebraMap _ E.κ) (c y₀ i j); have c' := congrArg (algebraMap _ E.κ) (c' y₀ i j)
      rw [figureMatrix_apply] at k c'
      have e₁ : R.r (figureMatrix d ∅ id (parameters₂ X) y i j) = algebraMap _ _ (figureMatrix d ∅ id (Sum.elim t l) (f y₀) i j) := congrFun₂ e₁ i j
      simp only [map_mul, e₁, ← Sum.comp_elim, ← map_mon, Lat.r_const, AlgHom.commutes, Algebra.algebraMap_self_apply, id] at k c c'
      refine mul_left_cancel₀ (N (mon_ne (d := d') (Q := ∅ᶜ) (i := i) (k := j) fun q _ z => (ne q z).elim)) (k.trans ?_)
      rw [Matrix.map_apply, eq_div_of_mul_eq (N (na' j)) c', eq_div_of_mul_eq (N (na j)) c]
      have := N (na i); have := N (na j); have := N (na' j); field_simp
    have el {y y₀} (e : y.map R.r = (f y₀).map (algebraMap _ _)) : El.map R.r ⟨F y, 0⟩ = El.map (algebraMap _ _) ⟨f' y₀, 0⟩ :=
      El.ext (K e) (funext fun _ => (map_zero R.r).trans (map_zero (algebraMap E.Λ E.κ)).symm)
    exact Pl.ext (congrArg (·.w) r) (congrArg (·.δ) r) (funext fun _ => Lat.r_const _) (funext₂ fun v g => el (congrArg (fun P => (P.c v g).y) r))
      (funext fun g => el (congrArg (fun P => (P.x g).y) r)) (congrArg (·.η) r) (funext fun v => el (congrArg (fun P => (P.j v).y) r))
      (funext fun _ => Lat.r_const _) (funext fun g => K (congrArg (·.r g) r))
  rw [← eq] at sol flag dt
  refine ⟨x', rfl, (fl_le_ker_iff _).2 ⟨(st'.jet_iff x').2 sol, nofun, flag⟩, ?_, dat_ext (local_comp loc' _) ?_⟩
  · rintro (j | j)
    · exact (congrArg (·.t j) eq).trans (congrArg (fun P => algebraMap E.Λ R (P.t j)) h').symm
    · exact (congrArg (·.l j) eq).trans (congrArg (fun P => algebraMap E.Λ R (P.l j)) h').symm
  · rwa [Tay.comp_f, Tay.comp_f, uT_map_comp_hk ok injective_id, uT_map_comp_hk ok' injective_id]

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
