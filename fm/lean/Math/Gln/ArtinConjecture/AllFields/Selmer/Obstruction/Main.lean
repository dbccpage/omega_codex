import Gln.ArtinConjecture.AllFields.Selmer.Obstruction.GreenbergWiles
import Gln.ArtinConjecture.AllFields.Selmer.Obstruction.FiniteModules

namespace ArtinAllFields.AppS.SelmerObstruction
open ArtinSoluble DiscreteCohomology Dual Function
variable {p n : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {R R' M M' A : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup A]
  {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ A}

theorem exists_zmod (hB : IsDual ρ ρ' B) : ∃ (n : ℕ) (B' : M →+ M' →+ ZMod (p ^ n)), IsDual ρ ρ' B' ∧ (∀ m : M, p ^ n • m = 0) ∧
    ∀ w : Place p, ∀ x ∈ Z1 ρ w.D, ∀ y ∈ Z1 ρ' w.D, pair w B' x y = 0 → pair w B x y = 0 := by
  have := hB.pt.finiteA
  obtain ⟨n, hn⟩ : ∃ n, Nat.card A = p ^ n := IsPGroup.exists_card_eq (G := Multiplicative A) fun g => hB.tors.imp fun _ h => h g.toAdd
  have e : A ≃+ ZMod (p ^ n) := hn ▸ (zmodAddCyclicAddEquiv hB.cyclic).symm
  refine ⟨n, B.compr₂ e, ⟨⟨.zmod n, fun g x y => (congrArg e (hB.equiv g x y)).trans (map_pmul hB.tors (.zmod n) e.toAddMonoidHom _ _)⟩,
    hB.left, hB.right, inferInstance, fun x h => hB.sepLeft x fun y => e.map_eq_zero_iff.1 (h y),
    fun x h => hB.sepRight x fun y => e.map_eq_zero_iff.1 (h y)⟩, fun m => hB.sepLeft _ fun y => ?_, fun w x hx y hy h =>
    e.map_eq_zero_iff.1 ((pair_map hB.toIsPairing hx hy (.zmod n) e.toAddMonoidHom (B.compr₂ e) x y fun _ _ _ _ => rfl).symm.trans h)⟩
  rw [map_nsmul, AddMonoidHom.smul_apply, ← hn, card_nsmul_eq_zero']

theorem exists_finite (hS : IsLevel K S) (hB : IsDual ρ ρ' B) (L : σ → Submodule R (K.toSubgroup → M)) :
    ∃ (Λ : Type) (_ : AddCommGroup Λ) (_ : Finite Λ) (l : Λ →+ σ → K.toSubgroup → M), (∀ x i, l x i ∈ L i) ∧
      ∀ y ∈ Orth S v ρ' B l, ∀ i, ∀ x ∈ L i, pair (v i) B x y.1 = 0 := by
  classical
  have := finite_Z1S hB.right hS.toIsPrimeSet
  have (y : Z1S ρ' S) (i) : ∃ x ∈ L i, pair (v i) B x y.1 = 0 → ∀ x ∈ L i, pair (v i) B x y.1 = 0 := by
    by_contra! h
    obtain ⟨x, hx, e⟩ := (h 0 (zero_mem _)).2
    exact e (h x hx).1
  choose x hx h using this
  let Λ : AddSubgroup (σ → K.toSubgroup → M) := .closure (.range fun y : Z1S ρ' S × σ => Pi.single y.2 (x y.1 y.2))
  have le : Λ ≤ (Submodule.pi .univ L).toAddSubgroup := (AddSubgroup.closure_le _).2 <| Set.range_subset_iff.2 fun y i _ => by
    rcases eq_or_ne i y.2 with rfl | e
    exacts [by simpa using hx _ _, by simp [e]]
  have t : IsTorsionKilledByPow p Λ := hB.left.torsion.imp fun _ h _ => Subtype.ext (funext₂ fun _ _ => h _)
  refine ⟨Λ, inferInstance, t.finite, Λ.subtype, fun x i => le x.2 i trivial, fun y o i => h y i ?_⟩
  have := o ⟨_, AddSubgroup.subset_closure ⟨(y, i), rfl⟩⟩
  rw [Fintype.sum_eq_single i fun j e => pair_eq_zero_left hB.toIsPairing (by simp [e]) (Z1_anti le_top y.2.1)] at this
  simpa using this

theorem smul_obstruction (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B)
    (hu : ∀ w ∉ S, TrivialOn ρ w.I) (L : σ → Submodule R (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D) (k : ℕ)
    (hk : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B x y = 0) → k • y ∈ B1 ρ' ⊤)
    {c : K.toSubgroup → K.toSubgroup → M} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k • c a b = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, k • t i - u ∈ L i := by
  obtain ⟨n, B', dM, tors, hB'⟩ := exists_zmod hB
  obtain ⟨Λ, _, _, l, lL, hΛ⟩ := exists_finite (v := v) hS dM L
  have gM : Good n S ρ := ⟨hB.left.finite, hB.left.smooth, tors, hu⟩
  obtain ⟨I, _, ξ, j, r, u, gI, ej, rj, su, lu, du⟩ := gM.efface hS hc hl
  obtain ⟨W, _, τ, ι, q, gW, eι, eq, inj, qj, gen, univ⟩ : ∃ (W : Type) (_ : AddCommGroup W) (τ : Representation ℤ K.toSubgroup W) (ι : M →+ W)
      (q : I →+ W), Good n S τ ∧ (∀ g m, ι (ρ g m) = τ g (ι m)) ∧ (∀ g m, q (ξ g m) = τ g (q m)) ∧ Injective ι ∧ (∀ m, q (j m) = ι (k • m)) ∧
      (∀ x, ∃ m f, ι m + q f = x) ∧ ∀ (a : M →+ ZMod (p ^ n)) (b : I →+ ZMod (p ^ n)), (∀ m, b (j m) = a (k • m)) →
        ∃ Y : W →+ ZMod (p ^ n), (∀ m, Y (ι m) = a m) ∧ ∀ f, Y (q f) = b f := by
    obtain ⟨χ, gX, hχ⟩ := gM.prod gI
    obtain ⟨W, _, τ, q, gW, eq, ex, sur⟩ := gX.coker (ρ := ρ) ((-(k • AddMonoidHom.id M)).prod j) (by simp [hχ, ej])
    refine ⟨W, inferInstance, τ, q.comp (.inl _ _), q.comp (.inr _ _), gW, by simp [← eq, hχ], by simp [← eq, hχ],
      (injective_iff_map_eq_zero _).2 fun m h => ?_, fun m => sub_eq_zero.1 ((map_sub q _ _).symm.trans ((ex _).2 ⟨m, by simp⟩)),
      sur.forall.2 fun x => ⟨x.1, x.2, by simp [← map_add]⟩, fun a b h => ⟨q.liftOfSurjective sur ⟨a.coprod b, fun x hx => ?_⟩, by simp, by simp⟩⟩
    · obtain ⟨x, e⟩ := (ex _).1 h
      obtain rfl : x = 0 := by simpa [rj] using congr(r $(e).2)
      simpa using congr($(e.symm).1)
    obtain ⟨m, rfl⟩ := (ex _).1 hx
    simp [h]
  obtain ⟨Q, _, κ, π, gQ, eπ, ex, sur⟩ := gW.coker ι eι
  have πι := ex.apply_apply_eq_zero
  obtain ⟨ξ', dI⟩ := exists_dual gI.isFin gI.tors
  obtain ⟨τ', dW⟩ := exists_dual gW.isFin gW.tors
  obtain ⟨κ', dQ⟩ := exists_dual gQ.isFin gQ.tors
  obtain ⟨C, _, _, μ, s, hμ, μs⟩ : ∃ (C : Type) (_ : AddCommGroup C) (_ : Finite C) (μ : C →+ σ → K.toSubgroup → I) (s : C),
      (∀ x i, μ x i ∈ Z1 ξ (v i).D) ∧ ∀ i g, μ s i g = u g - j (t i g) := by
    refine ⟨AddSubgroup.zmultiples fun i g => u g - j (t i g), inferInstance, (IsOfFinAddOrder.finite_zmultiples (isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨p ^ n, NeZero.pos _, funext₂ fun _ _ => gI.tors _⟩)), AddSubgroup.subtype _, ⟨_, AddSubgroup.mem_zmultiples _⟩, ?_, fun _ _ => rfl⟩
    rintro ⟨_, m, rfl⟩ i
    refine (Z1 ξ (v i).D).smul_mem m (x := fun g => u g - j (t i g)) ⟨(su.anti le_top).comp₂ (hs i) (· - j ·), fun a b ha hb => ?_⟩
    have := du a b
    simp only [ht i a b ha hb, map_add, map_sub, ej] at this ⊢
    linear_combination (norm := abel) this
  have dq (a b) : ι (k • c a b) = τ a (q (u b)) - q (u (a * b)) + q (u a) := by rw [← qj, du, map_add, map_sub, eq]
  have zh : (fun g => π (q (u g))) ∈ Z1 κ ⊤ := ⟨su.comp₂ su fun a _ => π (q a), fun a b _ _ => by
    have := congrArg π (dq a b)
    rw [πι, map_add, map_sub, eπ] at this
    linear_combination (norm := abel) this⟩
  obtain ⟨H, zH, πH, x, loc⟩ := exists_lift hK hS hv dM dW dQ hu gW.unram gQ.unram eι eπ inj ex sur l (fun x i => (hL i).2 (lL x i))
    (((q.compLeft _).compLeft _).comp μ) (fun x i => z1_map (hμ x i) q eq) (by
      rintro ⟨⟨y, zy⟩, o⟩
      obtain ⟨m', hm⟩ := hk y zy fun i x hx => hB' _ x ((hL i).2 hx) y (Z1_anti le_top zy.1) (hΛ _ o i x hx)
      obtain ⟨d, bd, ud, hd⟩ : ∃ d ∈ B1 ξ' ⊤, (∀ w ∉ S, ∀ g : K.toSubgroup, ↑g ∈ w.I → d g = 0) ∧ ∀ g m, d g (j m) = B' (k • m) (y g) := by
        let b := (B'.flip m').comp r
        refine ⟨fun g => ξ' g b - b, ⟨b, fun _ _ => rfl⟩, fun w hw g hg => sub_eq_zero.2 (AddMonoidHom.ext fun f => ?_), fun g m => ?_⟩
        · have := dI.equiv g f b
          rwa [gI.unram w hw g hg, Cheb.eps_I (fun h => hw (hS.pPlaces_subset h)) hg, Units.val_one, pmul_one (.zmod n)] at this
        obtain ⟨m, rfl⟩ := (ρ.apply_bijective g).2 m
        rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, show k • y g = _ from hm g trivial, map_sub, AddMonoidHom.sub_apply, dM.equiv]
        refine congrArg₂ _ ?_ (by simp [b, rj])
        rw [ej]
        exact (dI.equiv g _ b).trans (by simp [b, rj])
      choose Y Yι Yq using fun g => univ (B'.flip (y g)) (d g) (hd g)
      simp only [AddMonoidHom.flip_apply] at Yι
      have zd := B1_le_Z1 dI.right.smooth bd
      refine ⟨⟨Y, ⟨(zy.1.1.comp₂ zd.1 Prod.mk).imp fun U h a g ha hg hU => AddMonoidHom.ext fun x => ?_, fun a b ha hb =>
        AddMonoidHom.ext ((τ.apply_bijective a).2.forall.2 fun x => ?_)⟩, fun w hw g hg => AddMonoidHom.ext fun x => ?_⟩, Yι, fun s i =>
        .trans (pair_congr _ fun _ _ => by exact Yq _ _) (pair_eq_zero_right dI.toIsPairing (hμ s i) (B1_anti le_top bd))⟩
      all_goals obtain ⟨m, f, rfl⟩ := gen x
      · simp only [map_add, Yι, Yq, Prod.mk.inj (h a g ha hg hU)]
      · rw [AddMonoidHom.add_apply, show τ' a (Y b) (τ a _) = pmul _ (Y b _) from dW.equiv a _ _]
        simp only [map_add, ← eι, ← eq, Yι, Yq, zy.1.2 a b ha hb, zd.2 a b ha hb, dM.equiv, AddMonoidHom.add_apply,
          show ξ' a (d b) (ξ a f) = pmul _ (d b f) from dI.equiv a _ _]
        abel
      simp [Yι, Yq, zy.2 w hw g hg, ud w hw g hg])
    ⟨zh, fun w hw g hg => by simpa only [← lu w hw 1 g hg, one_mul] using Z1.map_one zh⟩ s (fun i g => by simp [μs, qj, πι])
  choose U hU using fun g => (ex (q (u g) - H g)).1 (by rw [map_sub, πH, sub_self])
  refine ⟨U, (su.comp₂ zH.1.1 (q · - ·)).imp fun _ h a g ha hg m => inj (by simpa only [hU] using h a g ha hg m),
    fun w hw a g hg => inj (by simp [hU, lu w hw a g hg, zH.1.2 a g trivial trivial, zH.2 w hw g hg]), fun a b => inj ?_, fun i => ?_⟩
  · simp only [dq, map_add, map_sub, eι, hU, zH.1.2 a b trivial trivial]; abel
  obtain ⟨m, hm⟩ := loc i
  refine ((L i).sub_mem_iff_left (lL x i)).1 ((hL i).1 ⟨m, fun g hg => inj ?_⟩)
  simp [hU, hm g hg, μs, qj]; abel

end ArtinAllFields.AppS.SelmerObstruction
