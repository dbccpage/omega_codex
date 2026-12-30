import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
open ArtinSoluble.CA IsLocalRing SerAux
variable {O σ τ A B : Type} [CommRing O] [IsCNL O] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]

theorem local_series (τ) (h : IsLocalHom (algebraMap O A)) : IsLocalHom (algebraMap O (MvPowerSeries τ A)) :=
  ⟨fun a u => h.1 a (by simpa [MvPowerSeries.algebraMap_apply] using u.map MvPowerSeries.constantCoeff)⟩

theorem exists_eval [IsCNL B] [Finite τ] (j : A →ₐ[O] B) {a : τ → B} (m : ∀ i, a i ∈ maximalIdeal B) :
    ∃ β : MvPowerSeries τ A →ₐ[O] B, (∀ c, β (.C c) = j c) ∧ ∀ i, β (.X i) = a i := by
  obtain ⟨e, h⟩ := Ser.exists_equiv (O := B) (σ := τ)
  have : IsLocalHom (algebraMap B B) := ⟨fun _ => id⟩
  obtain ⟨f, k⟩ : ∃ f : MvPowerSeries τ B →ₐ[B] B, ∀ i, f (.X i) = a i := ⟨(Ser.ev B a).comp e.symm.toAlgHom, by simp [← h, Ser.ev_X m]⟩
  exact ⟨(f.restrictScalars O).comp (MvPowerSeries.mapAlgHom j), fun c => (congrArg f (MvPowerSeries.map_C _ c)).trans (f.commutes _), by simpa [MvPowerSeries.mapAlgHom_apply]⟩

theorem exists_free [IsCNL B] (x : Ser O σ →ₐ[O] B) [IsLocalHom x] (U : Set σ) (s : Finset σ) : ∃ y : Ser O σ →ₐ[O] MvPowerSeries s B, IsLocalHom y ∧
    (∀ i ∈ U, y (Ser.X O i) = .C (x (Ser.X O i))) ∧ ∀ i : s, i.1 ∉ U → y (Ser.X O i) = .X i := by
  have := local_series (O := O) (A := B) s ⟨fun a u => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (.of_map x _ (by rwa [x.commutes]))⟩
  let a (i) : MvPowerSeries s B := if i ∈ U then .C (x (Ser.X O i)) else if h : i ∈ s then .X ⟨i, h⟩ else 0
  have m (i) : a i ∈ maximalIdeal _ := by
    unfold a; split_ifs
    exacts [fun u => Ser.X_mem (O := O) i (.of_map x _ (u.map MvPowerSeries.constantCoeff)), Fr.X_mem _, zero_mem _]
  exact ⟨Ser.ev O a, (Ser.isLocalHom_iff _).2 fun i => by rw [Ser.ev_X m]; exact m i, fun i h => (Ser.ev_X m i).trans (if_pos h),
    fun i h => (Ser.ev_X m _).trans ((if_neg h).trans (dif_pos i.2))⟩

theorem cut_le_map {Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop} (U : Set σ) (π : Ser O σ →ₐ[O] Ser O σ) (hπ : ∀ i, π (Ser.X O i) = if i ∈ U then Ser.X O i else 0)
    (h : ∀ (B B' : Type) [CommRing B] [CommRing B'] [IsCNL B] [IsCNL B'] (c : B →+* B') [IsLocalHom c] (a a'), (∀ i ∈ U, a' i = c (a i)) → Φ B a → Φ B' a') :
    Ser.cut O Φ ≤ (Ser.cut O Φ).map π := fun r m => by
  obtain ⟨s, r, rfl⟩ := exists_inc r
  have : IsLocalHom (res O s) := ⟨(IsLocalHom.of_surjective (res O s).toRingHom fun x => ⟨_, res_inc x⟩).1⟩
  obtain ⟨α, -, α₁, α₂⟩ := exists_free (res O s) U s
  obtain ⟨β, β₁, β₂⟩ := exists_eval ((res O s).comp (π.comp (inc O s))) (Fr.X_mem (σ := s))
  have e : AlgHom.id O _ = β.comp (α.comp (inc O s)) := alg_ext (maximalIdeal _) Fr.X_mem fun i => by
    by_cases u : i.1 ∈ U <;> simp [α₁, α₂, β₁, β₂, u, hπ, res_X]
  have := AnalyticLocalRing.sep O (B := Ser O σ)
  have e' : π.comp (inc O s) = (inc O s).comp ((res O s).comp (π.comp (inc O s))) := alg_ext (maximalIdeal _) (Ser.inc_X_mem π s) fun i => by
    by_cases u : i.1 ∈ U <;> simp [u, hπ, res_X]
  have co (d) : (α (inc O s r)).coeff d ∈ (Ser.cut O Φ).comap (inc O s) := by
    simp only [Ideal.mem_comap, Ser.cut, Submodule.mem_iInf] at m ⊢
    intro B _ _ _ x _ hx
    obtain ⟨y, l, y₁, y₂⟩ := exists_free x U s
    have : IsLocalHom (MvPowerSeries.C (σ := s) (R := B)) := ⟨fun _ u => u.map MvPowerSeries.constantCoeff⟩
    have k : y.comp (inc O s) = (MvPowerSeries.mapAlgHom (x.comp (inc O s))).comp (α.comp (inc O s)) :=
      alg_ext (maximalIdeal _) (fun i u => Ser.inc_mem_max.2 (Fr.X_mem i) (.of_map y _ u)) fun i => by by_cases u : i.1 ∈ U <;> simp [α₁, α₂, y₁, y₂, u, res_X, MvPowerSeries.mapAlgHom_apply]
    exact congrArg (MvPowerSeries.coeff d) (congr($k r).symm.trans (m _ _ _ inferInstance y l (h _ _ MvPowerSeries.C _ _ y₁ hx)))
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian ((Ser.cut O Φ).comap (inc O s)))
  choose c hc using fun d => (Submodule.mem_span_range_iff_exists_fun _).1 (ha.ge (co d))
  let g (i) : MvPowerSeries s (MvPowerSeries s O) := fun d => c d i
  rw [show r = β (α (inc O s r)) from congr($e r), show α (inc O s r) = ∑ i, g i * .C (a i) from
    MvPowerSeries.ext fun d => by simp only [map_sum, MvPowerSeries.coeff_mul_C]; exact (hc d).symm]
  simp only [map_sum, map_mul, β₁]
  refine sum_mem fun i _ => Ideal.mul_mem_left _ _ ?_
  rw [← AlgHom.comp_apply, ← e']
  exact Ideal.mem_map_of_mem π (ha.le (Submodule.subset_span ⟨i, rfl⟩))

variable {p n a : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {R : Type} [CommRing R]

theorem rel₀_sub {φ₀ : 𝕋 O F n →ₐ[O] Ser O τ} {φ : 𝕋 O F a →ₐ[O] Ser O τ} {G : Ser O τ →+* R} (e : Fin (a + 1) → Fin (n + 1)) (l : rel₀ O n S ≤ RingHom.ker (G.comp φ₀.toRingHom))
    (hδ : ∀ v g i, G (((uT O F n).map φ₀).δ v g (e i) - ((uT O F a).map φ).δ v g i) = 0)
    (hη : ∀ v (i : Fin _), G ((poly (((uT O F n).map φ₀).η v) %ₘ ((uT O F a).map φ).Q v).coeff i - ((uT O F a).map φ).η v i) = 0) :
    rel₀ O a S ≤ RingHom.ker (G.comp φ.toRingHom) := by
  let U : Set (TCo F a) := {c | match c with | .par (.δ ..) => True | .η v _ => v.1 ∉ S.primes | _ => False}
  obtain ⟨π, hπ⟩ := AnalyticLocalRing.ex (O := O) (fun i => @ite _ (i ∈ U) (Classical.propDecidable _) (Ser.X O i) 0) fun i => by split_ifs; exacts [Ser.X_mem _, zero_mem _]
  obtain ⟨j, hj⟩ := AnalyticLocalRing.ex (O := O) (B := 𝕋 O F n) (σ := TCo F a) (fun | .par (.δ v g i) => Ser.X O (.par (.δ v g (e i))) | _ => 0)
    fun i => by split; exacts [Ser.X_mem _, zero_mem _]
  refine (cut_le_map U π hπ fun B B' _ _ _ _ c _ x x' k h => ⟨fun v i => ?_, fun v m => funext fun i => ?_⟩).trans (Ideal.map_le_iff_le_comap.2 fun r m => ?_)
  rotate_left
  · rw [show (fun g => (Dat.of x').δ v g i) = fun g => c ((Dat.of x).δ v g i) from funext fun g => by simp [Dat.of, Par.of, k (.par (.δ v g i)) trivial]]
    exact ⟨fun _ _ => by rw [(h.1 v i).mul, map_mul], (h.1 v i).cont.localHom c, fun g m => by rw [(h.1 v i).tors g m, map_one]⟩
  · exact (k (.η v i) m).trans ((congrArg c (congrFun (h.2 v m) i)).trans c.map_zero)
  have k : j r ∈ rel₀ O n S := by
    simp only [rel₀, Ser.cut, Submodule.mem_iInf] at m ⊢
    refine fun B _ _ c x _ h => m B _ _ c (x.comp j) ⟨fun _ u => .of_map j _ (.of_map x _ u)⟩ ⟨fun v i => ?_, fun v _ => funext fun i => by simp [Dat.of, hj]⟩
    simpa [Dat.of, Par.of, hj] using h.1 v (e i)
  refine (Submodule.sub_mem_iff_right (RingHom.ker G) (l k)).1 (Ser.sub_mem (φ₀.comp j) (φ.comp π) ?_ r)
  rintro ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · simp [hj, hπ, U]
  · simpa [hj, hπ, U, uT, Dat.of, Par.of] using hδ v g i
  · by_cases m : TCo.η v i ∈ U
    swap; simp [hj, hπ, m]
    have z (i) : G (((uT O F n).map φ₀).η v i) = 0 := l <| by
      simp only [rel₀, Ser.cut, Submodule.mem_iInf]; exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
    have := hη v i
    rw [map_sub, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (Summands₂.mon_Q _ _).monic, Summands₂.map_poly, show G ∘ _ = 0 from funext z] at this
    simpa [hj, hπ, m, poly, uT, Dat.of] using this
  · simp [hj, hπ, U]

theorem rel₀_parts {C : Cut n} {g : C.𝕋₃ O F →+* R} {I J} (h : C.prod I J ≤ RingHom.ker g) (l : rel₀ O n S ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) :
    rel₀ O C.k S ≤ RingHom.ker (g.comp (C.in₁ _ _).toRingHom) ∧ rel₀ O C.k' S ≤ RingHom.ker (g.comp (C.in₂ _ _).toRingHom) :=
  have k := Ideal.span_le.1 (sup_le_iff.1 h).2
  ⟨rel₀_sub (sh C.c) l (fun v g i => k (Cut.Eqn.δ v g i)) fun v i => k (Cut.Eqn.η v i), rel₀_sub (sh C.c') l (fun v g i => k (Cut.Eqn.δ' v g i)) fun v i => k (Cut.Eqn.η' v i)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
