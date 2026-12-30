import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.OneLevelMaps

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck IntermediateField Classical
section
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} {T : BranchedGaloisCover k Q} {T' : BranchedGaloisCover K Q} {B : Subring (ℕ → T.KK)} {ν : B →+* T'.KK}

theorem one_lim (hμ : Function.Surjective μ) (h : IsUltraproductTower U μ (fun _ => T) T' B ν) (M : ℕ → Subgroup Q) (hn : ∀ l, (M l).Normal)
    (hM : ∀ N : OpenSubgroup Q, ∀ᶠ l in U, M l ≤ N) (θ : ∀ l, fx k T.af (M l) ≃+* fx k T.af (M l)) (hθ : ∀ l, IsSemilinearLevelMap T (M l) id id (θ l))
    (hu : ∀ φ : T'.KK →ₐ[K] T'.KK, (∀ d z, φ (T'.af d z) = T'.af d (φ z)) → ∀ z, φ z = z) (u : T.KK) :
    ∀ᶠ l in U, ∀ hu, θ l ⟨u, hu⟩ = ⟨u, hu⟩ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → T.KK → T.KK, ∀ l z hz, φ l z = (θ l ⟨z, hz⟩).1 :=
    ⟨fun l z => if hz : z ∈ fx k T.af (M l) then (θ l ⟨z, hz⟩).1 else 0, fun l z hz => dif_pos hz⟩
  have heq : ∀ f f' : B, ν f = ν f' ↔ ∀ᶠ l in U, f.1 l = f'.1 l := fun f f' => by
    rw [← sub_eq_zero, ← map_sub, h.ker]
    exact eventually_congr (.of_forall fun l => sub_eq_zero)
  have hin : ∀ f : B, ∀ᶠ l in U, f.1 l ∈ fx k T.af (M l) := fun f => by
    obtain ⟨N, D, e⟩ := (h.mem f.1).1 f.2
    filter_upwards [e, hM N] with l e1 e2 using one_le T e2 e1.1
  have hB : ∀ f : B, (fun l => φ l (f.1 l)) ∈ B := fun f => by
    obtain ⟨N, D, e⟩ := (h.mem f.1).1 f.2
    refine (h.mem _).2 ⟨N, D, ?_⟩
    filter_upwards [e, hM N] with l e1 e2
    obtain ⟨η, hη, hη'⟩ := one_res (hθ l) (hn l) Function.surjective_id (fun _ => Iff.rfl) e2
    have e3 : φ l (f.1 l) = (η ⟨_, e1.1⟩).1 := (hφ _ _ _).trans (hη' ⟨_, e1.1⟩).symm
    rw [e3]
    exact ⟨(η _).2, (one_deg hη _).le.trans e1.2⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : B → B, ∀ f l, (Φ f).1 l = φ l (f.1 l) := ⟨fun f => ⟨_, hB f⟩, fun _ _ => rfl⟩
  choose s hs using h.sur
  obtain ⟨t, ht⟩ : ∃ t : T'.KK → T'.KK, ∀ f, t (ν f) = ν (Φ f) := ⟨fun y => ν (Φ (s y)), fun f => (heq _ _).2 (((heq _ _).1 (hs (ν f))).mono
    fun l e => by rw [hΦ, hΦ, e])⟩
  have hc : ∀ c, t (algebraMap K _ c) = algebraMap K _ c := fun c => by
    obtain ⟨c, rfl⟩ := hμ c
    have e : (fun l => algebraMap k T.KK (c l)) ∈ B := (h.mem _).2 ⟨⊤, relfinrank ⊥ (fx k T.af (⊤ : OpenSubgroup Q)), .of_forall fun l =>
      ⟨IntermediateField.algebraMap_mem _ _, by rw [adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ _)]⟩⟩
    rw [← h.cst ⟨_, e⟩ c fun _ => rfl, ht, heq]
    refine .of_forall fun l => ?_
    rw [hΦ]
    exact (hφ _ _ (IntermediateField.algebraMap_mem _ _)).trans (congrArg Subtype.val ((hθ l).1 (c l)) :)
  let τ : T'.KK →ₐ[K] T'.KK :=
    { toFun := t
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_mul' := fun x y => by
        rw [← hs x, ← hs y, ← map_mul, ht, ht, ht, ← map_mul, heq]
        filter_upwards [hin (s x), hin (s y)] with l e1 e2
        show _ = (Φ (s x)).1 l * (Φ (s y)).1 l
        rw [hΦ, hΦ, hΦ, hφ _ _ e1, hφ _ _ e2]
        exact (hφ _ _ (mul_mem e1 e2)).trans (congrArg Subtype.val (map_mul (θ l) ⟨_, e1⟩ ⟨_, e2⟩) :)
      map_add' := fun x y => by
        rw [← hs x, ← hs y, ← map_add, ht, ht, ht, ← map_add, heq]
        filter_upwards [hin (s x), hin (s y)] with l e1 e2
        show _ = (Φ (s x)).1 l + (Φ (s y)).1 l
        rw [hΦ, hΦ, hΦ, hφ _ _ e1, hφ _ _ e2]
        exact (hφ _ _ (add_mem e1 e2)).trans (congrArg Subtype.val (map_add (θ l) ⟨_, e1⟩ ⟨_, e2⟩) :)
      commutes' := hc }
  have hA : ∀ (f : B) q, (fun l => T.af q (f.1 l)) ∈ B := fun f q => by
    obtain ⟨N, D, e⟩ := (h.mem f.1).1 f.2
    obtain ⟨N', hN⟩ := one_conj T N q
    exact (h.mem _).2 ⟨N', D, e.mono fun l e1 => ⟨(hN _ e1.1).1, (hN _ e1.1).2.le.trans e1.2⟩⟩
  have h1 := hu τ fun d z => by
    show t _ = T'.af d (t z)
    rw [← hs z, ht, ← h.eqv (s z) ⟨_, hA (s z) d⟩ d fun _ => rfl, ← h.eqv (Φ (s z)) ⟨_, hA (Φ (s z)) d⟩ d fun _ => rfl, ht, heq]
    filter_upwards [hin (s z)] with l e1
    show _ = T.af d ((Φ (s z)).1 l)
    rw [hΦ, hΦ, hφ _ _ e1]
    exact (hφ _ _ (af_apply_mem_fx_of_normal T (hn l) d e1)).trans ((hθ l).2 d ⟨_, e1⟩ ⟨_, _⟩ rfl)
  obtain ⟨N, hN⟩ := one_lev T u
  have e : (fun _ => u) ∈ B := (h.mem _).2 ⟨N, _, .of_forall fun l => ⟨hN, le_rfl⟩⟩
  have h2 := (heq _ _).1 ((ht ⟨_, e⟩).symm.trans (h1 (ν ⟨_, e⟩)))
  filter_upwards [h2] with l e1 hu
  rw [hΦ] at e1
  exact Subtype.ext ((hφ l u hu).symm.trans e1)
end

theorem one_of (hU : allEquivariantEmbeddingUnique) (hP : UltrapowerProperties) (hK : allTowerSecondProperty) (h0 : allUltraproductTowerBase) : allTowerFirstProperty := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b hS hι T hT N
  by_contra hne
  push Not at hne
  obtain ⟨W, hW⟩ := one_chain hS
  choose M hM θ hθ z hz hz' using fun l => hne (W l)
  obtain ⟨⟨K, _, μ, hμ⟩, h2⟩ := hP k Unit 2 0 le_rfl
  obtain ⟨_, _, h3, U, hker, -⟩ := h2 K μ hμ
  have hle : ∀ P : ℕ → Prop, (∀ᶠ l in atTop, P l) → ∀ᶠ l in U, P l := fun P e => by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at e
    have := (hker _).1 (hμ.2 (fun l => if P l then 0 else 1) (e.subset fun l hl hp => hl (if_pos hp)))
    exact this.mono fun l hl => by_contra fun hp => one_ne_zero ((if_neg hp).symm.trans hl)
  have hM' : ∀ V : OpenSubgroup Q, ∀ᶠ l in U, (M l).toSubgroup ≤ V := fun V => (hle _ (hW V)).mono fun l e => (hM l).trans e
  obtain ⟨T', B, ν, hUt, hT'⟩ := h0 p k K Q a b hS U μ (fun _ => T) hμ.1 hker fun _ => hT
  have h4 := one_lim hμ.1 hUt (fun l => (M l).toSubgroup) (fun l => (M l).isNormal') hM' θ hθ (equivariant_algHom_apply_eq_self hU hS (h3 p hι) hT')
  obtain ⟨n, hn⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N N.isOpen).1
  obtain ⟨u, hu, v, hv, -, -, huv⟩ := (hK k Q T.KK T.af N n T.lin hn).2.2.2.2.2.2
  obtain ⟨l, e1, e2, e3⟩ := ((hM' N).and ((h4 u).and (h4 v))).exists
  have key : ∀ x ∈ k⟮u, v⟯, ∃ hx, θ l ⟨x, hx⟩ = ⟨x, hx⟩ := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨one_le T e1 hu, e2 _⟩
      · exact ⟨one_le T e1 hv, e3 _⟩
    | algebraMap c => exact ⟨IntermediateField.algebraMap_mem _ _, (hθ l).1 c⟩
    | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, (map_add (θ l) ⟨x, h1.1⟩ ⟨y, h2.1⟩).trans (by rw [h1.2, h2.2]; rfl)⟩
    | inv x _ h1 => exact ⟨inv_mem h1.1, (map_inv₀ (θ l) ⟨x, h1.1⟩).trans (by rw [h1.2]; rfl)⟩
    | mul x y _ _ h1 h2 => exact ⟨mul_mem h1.1 h2.1, (map_mul (θ l) ⟨x, h1.1⟩ ⟨y, h2.1⟩).trans (by rw [h1.2, h2.2]; rfl)⟩
  exact hz' l (key (z l).1 (huv ▸ hz l)).2
end ProPGrothendieck.SurfaceActionLimitTower.C
