import Gln.GaussianModel.AllRanks.ModeratePlaces.UnitOrders

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter MeasureTheory

variable {Ω K : Lin} [Tensor Ω] [Tensor K] {k F : SubField Ω} {k₀ : SubField K} {β I ι : Type} [Finite ι] [Countable I] {h : β → Height k F}
  {h₀ : β → Height k₀ ⊤} {𝒰 : Ultrafilter I} {s δ : ℝ}

namespace Place

theorem exists_ultrapowerEmbedding (𝒰 : Ultrafilter I) (σ : PartialFieldEmb F K) : ∃ τ : PartialFieldEmb (F.upow 𝒰) (FieldUltrapower 𝒰 K),
    ∀ {ι : Type} [Finite ι] {Y : I → Ω.Sub ι}, (∀ i, F (Y i)) → τ (ulim 𝒰 Y) = ulim 𝒰 fun i => σ (Y i) := by
  have ex (ι : Type) [Finite ι] (X : (FieldUltrapower 𝒰 Ω).Sub ι) : ∃ Z, ∀ Y : I → Ω.Sub ι, (∀ i, F (Y i)) → ulim 𝒰 Y = X → Z = ulim 𝒰 fun i => σ (Y i) := by
    by_cases e : ∃ Y : I → Ω.Sub ι, (∀ i, F (Y i)) ∧ ulim 𝒰 Y = X
    swap; · exact ⟨⊥, fun Y m q => absurd ⟨Y, m, q⟩ e⟩
    obtain ⟨X, m, rfl⟩ := e
    refine ⟨ulim 𝒰 fun i => σ (X i), fun Y n e => dist_eq_zero.1 (Eq.trans ?_ (dist_eq_zero.2 e.symm))⟩
    exact tendsto_nhds_unique ((tendsto_dist_ultralimit ..).congr fun i => σ.dist_eq (m i) (n i)) (tendsto_dist_ultralimit ..)
  choose τ e using ex
  have rep {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒰 Ω).Sub ι} (m : F.upow 𝒰 X) := USize.const (h := Empty.elim) le_rfl m
  refine ⟨⟨⟨⟨τ _, fun m n => ?_, fun f _ m => ?_, fun f _ m => ?_⟩, fun m => ?_⟩, fun g _ m => ?_⟩, fun m => e _ _ _ m rfl⟩
  all_goals obtain ⟨X, rfl, m, -⟩ := rep m; simp only [e _ _ _ m rfl]
  · obtain ⟨Y, rfl, n, -⟩ := rep n
    rw [e _ _ _ n rfl, e _ _ _ (fun i => F.inf (m i) (n i)) (by simp)]; simp [σ.map_inf (m _) (n _)]
  · rw [e _ _ _ (fun i => F.map (f := f) (m i)) (by simp)]; simp [σ.map_map f (m _)]
  · rw [e _ _ _ (fun i => F.comap (f := f) (m i)) (by simp)]; simp [σ.map_comap f (m _)]
  · exact tendsto_nhds_unique ((tendsto_rk_ultralimit ..).congr fun i => σ.rk_eq (m i)) (tendsto_rk_ultralimit ..)
  · rw [e _ _ _ (fun i => F.perm_mem g (m i)) (by simp)]; simp [σ.map_perm g (m _)]

def ultrapowerEmbedding (𝒰 : Ultrafilter I) (σ : PartialFieldEmb F K) : PartialFieldEmb (F.upow 𝒰) (FieldUltrapower 𝒰 K) := (exists_ultrapowerEmbedding 𝒰 σ).choose

theorem ultrapowerEmbedding_ultralimit (σ : PartialFieldEmb F K) {Y : I → Ω.Sub ι} : (∀ i, F (Y i)) → ultrapowerEmbedding 𝒰 σ (ulim 𝒰 Y) = ulim 𝒰 fun i => σ (Y i) := (exists_ultrapowerEmbedding 𝒰 σ).choose_spec

variable (h h₀) in
structure Transfer where
  emb : PartialFieldEmb F K
  le : k ≤ F
  packings : k.HasPackings
  swaps : k.Swaps F
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X → k₀ (emb X)
  size {ι : Type} [Finite ι] {X : Ω.Sub ι} {b : β} {s δ : ℝ} : F X → HasSize ((h b).emb X) s δ → HasSize ((h₀ b).emb (emb X)) s δ

namespace Transfer

variable (T : Transfer h h₀) {X : (FieldUltrapower 𝒰 Ω).Sub ι} {f : (FieldUltrapower 𝒰 Ω).Map Unit Unit} {f' : (FieldUltrapower 𝒰 K).Map Unit Unit}

theorem usize : USize h 𝒰 X s δ → USize h₀ 𝒰 (ultrapowerEmbedding 𝒰 T.emb X) s δ := fun ⟨_, e, m, w⟩ =>
  ⟨_, e ▸ (ultrapowerEmbedding_ultralimit _ m).symm, fun _ => trivial, fun b ε p => (w b ε p).mono fun i => T.size (m i)⟩

theorem mem (m : bounded h 𝒰 X) : bounded h₀ 𝒰 (ultrapowerEmbedding 𝒰 T.emb X) := fun δ p => (m δ p).imp fun _ => T.usize

@[reducible] def point (x : ValuedPoint (bounded h₀ 𝒰)) : ValuedPoint (bounded h 𝒰) := ⟨x.Field, ⟨fun X => x.point (ultrapowerEmbedding 𝒰 T.emb X),
  fun m => (x.point.rk_eq (T.mem m)).trans ((ultrapowerEmbedding 𝒰 T.emb).rk_eq (bounded_le m)), fun m n l => x.point.le_comap (T.mem m) (T.mem n)
    (((ultrapowerEmbedding 𝒰 T.emb).mono (bounded_le m) (Class.comap _ (bounded_le n)) l).trans_eq ((ultrapowerEmbedding 𝒰 T.emb).map_comap _ (bounded_le n)))⟩,
  fun g _ m => (congrArg (x.point ·) ((ultrapowerEmbedding 𝒰 T.emb).map_perm g (bounded_le m))).trans (x.point.map_perm g (T.mem m))⟩

theorem val_point (m : bounded h 𝒰 f.graph) (e : ultrapowerEmbedding 𝒰 T.emb f.graph = f'.graph) (x) :
    ((T.point x).Finite f ↔ x.Finite f') ∧ (T.point x).val f = x.val f' := by
  have t {b} : (T.point x).Takes f b ↔ x.Takes f' b := by rw [ValuedPoint.Takes, ValuedPoint.Takes, ← e, and_iff_right m, and_iff_right (T.mem m)]
  have i : (T.point x).Finite f ↔ x.Finite f' := ⟨fun p => (t.1 p.takes).finite, fun p => (t.2 p.takes).finite⟩
  exact ⟨i, (em (x.Finite f')).elim (fun p => (t.2 p.takes).val_eq) fun n => (ValuedPoint.val_of_not (mt i.1 n)).trans (ValuedPoint.val_of_not n).symm⟩

theorem exists_val (m : bounded h 𝒰 f.graph) : ∃ f' : (FieldUltrapower 𝒰 K).Map Unit Unit, ultrapowerEmbedding 𝒰 T.emb f.graph = f'.graph ∧
    ∀ x, ((T.point x).Finite f ↔ x.Finite f') ∧ (T.point x).val f = x.val f' :=
  have e := ((ultrapowerEmbedding 𝒰 T.emb).graph_onMap (f := f) (bounded_le m)).symm
  ⟨_, e, T.val_point m e⟩

end Transfer

end Place

namespace ModeratePlaces

open Place

variable (S : ModeratePlaces h₀ 𝒰) (T : Transfer h h₀)

@[reducible] def comap : ModeratePlaces h 𝒰 where
  Index := S.Index
  μ := S.μ
  place x := T.point (S.place x)
  le := T.le
  packings := T.packings
  swaps := T.swaps
  const x f m := by
    obtain ⟨f', e, v⟩ := T.exists_val (le_bounded T.le m)
    obtain ⟨Y, q, m, -⟩ := USize.const (h := Empty.elim) le_rfl m
    rw [(v _).1, (v _).2]
    exact S.const x (by rw [← e, ← q, ultrapowerEmbedding_ultralimit _ fun i => T.le (m i)]; exact SubField.uprod_ultralimit (.of_forall fun i => T.const (m i)))
  ae_sup m n := (S.ae_sup (T.mem m) (T.mem n)).mono fun x => (congrArg ((S.place x).point ·) ((ultrapowerEmbedding 𝒰 T.emb).map_sup (bounded_le m) (bounded_le n))).trans
  measurable f s := by
    by_cases m : bounded h 𝒰 f.graph
    · obtain ⟨f', -, v⟩ := T.exists_val m
      simpa only [(v _).2] using S.measurable f' s
    · simp [fun x => ValuedPoint.val_of_not (x := T.point (S.place x)) fun f => m f.1]
  mod p := (S.mod p).imp fun δ => .imp_right <| .imp fun C => .imp_right fun w f s u => by
    by_cases m : bounded h 𝒰 f.graph
    · obtain ⟨f', e, v⟩ := T.exists_val m
      simpa only [(v _).2] using w f' s (e ▸ T.usize u)
    · simp [fun x => ValuedPoint.val_of_not (x := T.point (S.place x)) fun f => m f.1, trimPole, ENNReal.ofReal_of_nonpos, p.le]
  mean := S.mean.imp fun C => .imp_right fun w f s u => by
    obtain ⟨f', e, v⟩ := T.exists_val u.bounded
    simpa only [(v _).2] using w f' s (e ▸ T.usize u)

theorem order_comap {X : I → InvertibleMatrixClass Ω} (x : IsBoundedSelfAgreeing h 𝒰 X) : ∀ᵐ x ∂S.μ, (S.comap T).order X x = S.order (fun i => (X i).map T.emb) x := by
  have size {Y : InvertibleMatrixClass Ω} {b s δ} (l : (h b).matrixSizes Y s δ) : (h₀ b).matrixSizes (Y.map T.emb) s δ :=
    (h₀ b).matrixSizes_matrixClass_iff.2 ⟨trivial, Auto.graph_map T.emb.toPHom l.1 ▸ T.size l.1 ((h b).matrixSizes_matrixClass_iff.1 (Y.matrixClass_rep.symm ▸ l)).2⟩
  have y : IsBoundedSelfAgreeing h₀ 𝒰 fun i => (X i).map T.emb := ⟨fun _ => InvertibleMatrixClass.over_top, x.within.imp fun _ w b ε p => (w b ε p).mono fun _ => size,
    fun b ε p => (x.agree b ε p).mono fun i l => by simpa only [InvertibleMatrixClass.map_div _ (x.over i) (x.over i)] using size l⟩
  filter_upwards [S.ae_within (a := fun i => Auto.map T.emb.toPHom (X i).rep) y (fun _ => trivial) y.agree] with z w
  refine (congrArg QuaternionForms.mean (T.val_point (IsBoundedSelfAgreeing.bounded (by simpa)) ?_ _).2).trans w.mean_pure
  rw [graph_ultralimitAuto, graph_ultralimitAuto, ultrapowerEmbedding_ultralimit (Y := fun i => (X i).rep.1.graph) _ x.over]
  exact congrArg _ (funext fun i => (Auto.graph_map _ (x.over i)).symm)

end ModeratePlaces

end Grand
