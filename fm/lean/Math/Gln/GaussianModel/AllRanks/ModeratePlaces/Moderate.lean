import Gln.GaussianModel.AllRanks.ModeratePlaces.MatrixValues
import Gln.GaussianModel.AllRanks.ModeratePlaces.MeasurableLaws

noncomputable section

namespace Grand.ModeratePlaces

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Place
open GaussianFoundations.Laurent (lin toOp Op)
open QuaternionForms (VField v rks pole)
open scoped ENNReal

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β I ι κ : Type} [Countable I] [Finite ι] [Finite κ] {h : β → Height k F} {𝒰 : Ultrafilter I}
  (S : ModeratePlaces h 𝒰) {X Y : (FieldUltrapower 𝒰 Ω).Sub ι} {f : (FieldUltrapower 𝒰 Ω).Map Unit Unit} {ε : ℝ}

theorem lawMeasurable (f) : LawMeasurable fun x => (S.place x).val f := S.measurable f

theorem ae_inf (a : bounded h 𝒰 X) (b : bounded h 𝒰 Y) : ∀ᵐ x ∂S.μ, (S.place x).point (X ⊓ Y) = (S.place x).point X ⊓ (S.place x).point Y :=
  (S.ae_sup a b).mono fun x => ((S.place x).point.map_inf_iff a b).2

theorem _root_.Grand.Place.rk_prod_sup_relOfMat {L : Lin} [Ranked L] (m : Mat ι κ) (X : L.Sub ι) :
    rk (X.prod ⊥ ⊔ relOfMat m) = rk (X.map m) + Nat.card ι := by
  have a : (X.prod ⊥ ⊓ relOfMat m).map .fst = X ⊓ ker m := by ext; simp only [mem_map_fst]; simp
  have b : (X.prod ⊥ ⊓ relOfMat m).comap .inr = ⊥ := by rw [← relImage_bot]; ext; simp +contextual
  have c := rk_map_fst_add (X.prod ⊥ ⊓ relOfMat m)
  have d := rk_sup_add_inf (X.prod ⊥) (relOfMat m)
  have g := (Lin.Map.ofMat m : L.Map ι κ).rk_graph
  simp only [a, b, rk_bot, rk_prod, Lin.Map.graph_ofMat] at c d g
  linarith [rk_exact m X]

theorem ae_map (m : Mat ι κ) (a : bounded h 𝒰 X) : ∀ᵐ x ∂S.μ, (S.place x).point (X.map m) = ((S.place x).point X).map m := by
  have b : bounded h 𝒰 (X.prod (⊥ : (FieldUltrapower 𝒰 Ω).Sub κ)) := Class.prod _ a (Class.bot _)
  have c : bounded h 𝒰 (relOfMat m) := Class.relOfMat _
  filter_upwards [S.ae_sup b c] with x e
  have r := (S.place x).point.rk_eq (Class.sup _ b c)
  rw [e, PSpec.map_prod _ a (Class.bot _), PSpec.map_bot, PSpec.map_relOfMat, rk_prod_sup_relOfMat, rk_prod_sup_relOfMat] at r
  exact (S.place x).point.map_map_of_rk m a (by linarith)

theorem ae_comap (m : Mat κ ι) (a : bounded h 𝒰 X) : ∀ᵐ x ∂S.μ, (S.place x).point (X.comap m) = ((S.place x).point X).comap m := by
  have e {L : Lin} (X : L.Sub ι) : X.comap m = (X.comap .snd ⊓ relOfMat m).map .fst := by ext; simp only [mem_map_fst]; simp
  have b : bounded h 𝒰 (X.comap (.snd : Mat (κ ⊕ ι) ι)) := Class.comap _ a
  have c : bounded h 𝒰 (relOfMat m) := Class.relOfMat _
  filter_upwards [S.ae_inf b c, S.ae_map .fst (Class.inf _ b c)] with x p q
  rw [e, q, p, PSpec.map_comap_snd _ a, PSpec.map_relOfMat, ← e]

theorem ae_relImage {R : (FieldUltrapower 𝒰 Ω).Sub (ι ⊕ κ)} (r : bounded h 𝒰 R) (a : bounded h 𝒰 X) :
    ∀ᵐ x ∂S.μ, (S.place x).point (R.relImage X) = ((S.place x).point R).relImage ((S.place x).point X) := by
  have b : bounded h 𝒰 (X.comap (.fst : Mat (ι ⊕ κ) ι)) := Class.comap _ a
  filter_upwards [S.ae_inf b r, S.ae_map .snd (Class.inf _ b r)] with x p q
  rw [relImage, q, p, PSpec.map_comap_fst _ a, relImage]

theorem ae_finite (a : bounded h 𝒰 f.graph) : ∀ᵐ x ∂S.μ, (S.place x).Finite f := by
  filter_upwards [S.ae_map .fst a, S.ae_comap .inr a] with x p q
  obtain ⟨b, e⟩ := (Op.exists_graph (Γ := (S.place x).point f.graph)).2 ⟨by simp [← p], by simp [← q]⟩
  obtain ⟨b, rfl⟩ := Laurent.toOp_surjective b
  exact ⟨a, b, e.symm⟩

theorem ae_rank (a : bounded h 𝒰 f.graph) : ∀ᵐ x ∂S.μ, ‖(S.place x).val f‖ = rk (f.graph.map .snd) := by
  filter_upwards [S.ae_map .snd a, S.ae_finite a] with x p q
  rw [← (S.place x).point.rk_eq (Class.map _ a), p, q.eq, ← (toOp _).rank_map]; rfl

theorem ae_integral (a : USize h 𝒰 f.graph 0 0) : ∀ᵐ x ∂S.μ, 0 ≤ v ((S.place x).val f) := by
  obtain ⟨C, -, c⟩ := S.mean
  filter_upwards [(lintegral_eq_zero_iff (S.lawMeasurable f).pole).1 (by simpa using c f 0 a)] with x e
  exact QuaternionForms.pole_eq_zero.1 e

theorem markov (p : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ f s t, USize h 𝒰 (Lin.Map.graph f) s δ → 0 < t →
    S.μ {x | ε ≤ rks (-t) ((S.place x).val f)} ≤ .ofReal (C * s / t) := by
  obtain ⟨δ, d, C, c, m⟩ := S.mod (half_pos p)
  refine ⟨δ, d, C / (ε / 2), by positivity, fun f s t a q => ?_⟩
  have o : 0 < t * (ε / 2) := by positivity
  refine (measure_mono fun x (l : ε ≤ _) => ?_).trans <| (meas_ge_le_lintegral_div ((S.lawMeasurable f).trimPole (ε / 2)).aemeasurable
    (ENNReal.ofReal_pos.2 o).ne' ENNReal.ofReal_ne_top).trans ?_
  · exact le_trans (by gcongr; linarith) (le_trimPole q.le _)
  · grw [m f s a, ← ENNReal.ofReal_div_of_pos o]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem ae_frequently {f : ℕ → (FieldUltrapower 𝒰 Ω).Map Unit Unit} {s : ℕ → ℝ} (q : ∀ n, 0 < s n)
    (a : ∀ δ > 0, ∀ᶠ n in atTop, USize h 𝒰 (f n).graph (s n) δ) (p : 0 < ε) :
    ∀ᵐ x ∂S.μ, ∃ C > 0, ∃ᶠ n in atTop, rks (-(C * s n)) ((S.place x).val (f n)) < ε := by
  obtain ⟨δ, d, C, c, m⟩ := S.mod (half_pos p)
  set u := fun n x => trimPole (ε / 2) ((S.place x).val (f n)) * (ENNReal.ofReal (s n))⁻¹
  have w (n) : Measurable (u n) := ((S.lawMeasurable _).trimPole _).mul_const _
  have b : ∫⁻ x, liminf (u · x) atTop ∂S.μ ≤ .ofReal C := (lintegral_liminf_le w).trans <| liminf_le_of_frequently_le' <|
    ((a δ d).mono fun n a => by
      rw [lintegral_mul_const _ ((S.lawMeasurable _).trimPole _)]
      exact ENNReal.div_le_of_le_mul ((m _ _ a).trans (ENNReal.ofReal_mul c.le).le)).frequently
  filter_upwards [ae_lt_top (.liminf w) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)] with x l
  obtain ⟨N, l⟩ := ENNReal.exists_nat_gt l.ne
  refine ⟨(N + 1) / (ε / 2), by positivity, (frequently_lt_of_liminf_lt (h := l)).mono fun n l => not_le.1 fun e => l.not_ge ?_⟩
  have := q n
  refine (ENNReal.le_div_iff_mul_le (.inl (by simpa)) (.inl (by simp))).2 (le_trans ?_ (le_trimPole (t := (N + 1) / (ε / 2) * s n) (by positivity) _))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
  refine ENNReal.ofReal_le_ofReal ?_
  grw [← e]
  field_simp
  linarith

end Grand.ModeratePlaces
