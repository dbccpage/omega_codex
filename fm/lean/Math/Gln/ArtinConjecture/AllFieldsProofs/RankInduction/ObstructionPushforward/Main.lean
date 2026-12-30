import Gln.ArtinConjecture.AllFields.Selmer.Obstruction.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.EndoObstructionModPullback
open ArtinAllFields ArtinSoluble DiscreteCohomology Dual Function ArtinAllFields.AppS.SelmerObstruction
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {R R' M M' R₁ R₁' M₁ M₁' A : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
  [Ring R₁] [Ring R₁'] [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₁'] [Module R₁' M₁'] [AddCommGroup A]
  {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ A}
  {ρ₁ : Representation R₁ K.toSubgroup M₁} {ρ₁' : Representation R₁' K.toSubgroup M₁'} {B₁ : M₁ →+ M₁' →+ A}

theorem exists_zmod_two (hB : IsDual ρ ρ' B) (hB₁ : IsDual ρ₁ ρ₁' B₁) : ∃ (n : ℕ) (e : A ≃+ ZMod (p ^ n))
    (B' : M →+ M' →+ ZMod (p ^ n)) (B₁' : M₁ →+ M₁' →+ ZMod (p ^ n)), IsDual ρ ρ' B' ∧ IsDual ρ₁ ρ₁' B₁' ∧
    (∀ m : M, p ^ n • m = 0) ∧ (∀ m : M₁, p ^ n • m = 0) ∧ (∀ m m', B' m m' = e (B m m')) ∧ (∀ m m', B₁' m m' = e (B₁ m m')) ∧
    (∀ w : Place p, ∀ x ∈ Z1 ρ w.D, ∀ y ∈ Z1 ρ' w.D, pair w B' x y = e (pair w B x y)) ∧
    ∀ w : Place p, ∀ x ∈ Z1 ρ₁ w.D, ∀ y ∈ Z1 ρ₁' w.D, pair w B₁' x y = e (pair w B₁ x y) := by
  have := hB.pt.finiteA
  obtain ⟨n, hn⟩ : ∃ n, Nat.card A = p ^ n := IsPGroup.exists_card_eq (G := Multiplicative A) fun g => hB.tors.imp fun _ h => h g.toAdd
  have e : A ≃+ ZMod (p ^ n) := hn ▸ (zmodAddCyclicAddEquiv hB.cyclic).symm
  refine ⟨n, e, B.compr₂ e, B₁.compr₂ e,
    ⟨⟨.zmod n, fun g x y => (congrArg e (hB.equiv g x y)).trans (map_pmul hB.tors (.zmod n) e.toAddMonoidHom _ _)⟩,
      hB.left, hB.right, inferInstance, fun x h => hB.sepLeft x fun y => e.map_eq_zero_iff.1 (h y),
      fun x h => hB.sepRight x fun y => e.map_eq_zero_iff.1 (h y)⟩,
    ⟨⟨.zmod n, fun g x y => (congrArg e (hB₁.equiv g x y)).trans (map_pmul hB₁.tors (.zmod n) e.toAddMonoidHom _ _)⟩,
      hB₁.left, hB₁.right, inferInstance, fun x h => hB₁.sepLeft x fun y => e.map_eq_zero_iff.1 (h y),
      fun x h => hB₁.sepRight x fun y => e.map_eq_zero_iff.1 (h y)⟩,
    fun m => hB.sepLeft _ fun y => ?_, fun m => hB₁.sepLeft _ fun y => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun w x hx y hy => pair_map hB.toIsPairing hx hy (.zmod n) e.toAddMonoidHom (B.compr₂ e) x y fun _ _ _ _ => rfl,
    fun w x hx y hy => pair_map hB₁.toIsPairing hx hy (.zmod n) e.toAddMonoidHom (B₁.compr₂ e) x y fun _ _ _ _ => rfl⟩
  all_goals rw [map_nsmul, AddMonoidHom.smul_apply, ← hn, card_nsmul_eq_zero']

theorem push_core (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B)
    (hu : ∀ w ∉ S, TrivialOn ρ w.I) (hB₁ : IsDual ρ₁ ρ₁' B₁) (hu₁ : ∀ w ∉ S, TrivialOn ρ₁ w.I)
    (L : σ → Submodule R (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D)
    (L₁ : σ → Submodule R₁ (K.toSubgroup → M₁)) (hL₁ : ∀ i, B1 ρ₁ (v i).D ≤ L₁ i ∧ L₁ i ≤ Z1 ρ₁ (v i).D)
    (k : M →+ M) (k' : M' →+ M') (hk : ∀ g m, k (ρ g m) = ρ g (k m)) (hkB : ∀ m m', B (k m) m' = B m (k' m'))
    (πM : M →+ M₁) (hπ : ∀ g m, πM (ρ g m) = ρ₁ g (πM m)) (ι' : M₁' →+ M') (hι : ∀ m m₁, B m (ι' m₁) = B₁ (πM m) m₁)
    (hdual : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B x y = 0) →
      ∃ y₁ ∈ Z1S ρ₁' S, (∀ i, ∀ x ∈ L₁ i, pair (v i) B₁ x y₁ = 0) ∧ (fun a => k' (y a) - ι' (y₁ a)) ∈ B1 ρ' ⊤)
    {c : K.toSubgroup → K.toSubgroup → M} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a)
    (hkill : ∃ u₁ : K.toSubgroup → M₁, SmoothOn ⊤ u₁ ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
      (∀ a b, πM (c a b) = ρ₁ a (u₁ b) - u₁ (a * b) + u₁ a) ∧ ∀ i, (fun a => πM (t i a)) - u₁ ∈ L₁ i) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k (c a b) = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, (fun a => k (t i a)) - u ∈ L i := by
  obtain ⟨n, e, B', B₁', dM, dM₁, tors, tors₁, hBe, hB₁e, pe, pe₁⟩ := exists_zmod_two hB hB₁
  have hB' (w : Place p) (x) (hx : x ∈ Z1 ρ w.D) (y) (hy : y ∈ Z1 ρ' w.D) (h : pair w B' x y = 0) : pair w B x y = 0 :=
    e.map_eq_zero_iff.1 ((pe w x hx y hy).symm.trans h)
  have hkB' (m : M) (m' : M') : B' (k m) m' = B' m (k' m') := by rw [hBe, hBe, hkB]
  have hι' (m : M) (m₁ : M₁') : B' m (ι' m₁) = B₁' (πM m) m₁ := by rw [hBe, hB₁e, hι]
  obtain ⟨Λ, _, _, l, lL, hΛ⟩ := exists_finite (v := v) hS dM L
  have gM : Good n S ρ := ⟨hB.left.finite, hB.left.smooth, tors, hu⟩
  have gM₁ : Good n S ρ₁ := ⟨hB₁.left.finite, hB₁.left.smooth, tors₁, hu₁⟩
  obtain ⟨u₁, su₁, lu₁, du₁, tu₁⟩ := hkill
  obtain ⟨I₀, _, ξ₀, j₀, r₀, u₀, gI₀, ej₀, rj₀, su₀, lu₀, du₀⟩ := gM.efface hS hc hl
  obtain ⟨ξ, gI, hξ⟩ := gM₁.prod gI₀
  obtain ⟨j, r, u, ej, rj, su, lu, du, jπ, uπ⟩ : ∃ (j : M →+ M₁ × I₀) (r : M₁ × I₀ →+ M) (u : K.toSubgroup → M₁ × I₀),
      (∀ g m, j (ρ g m) = ξ g (j m)) ∧ (∀ m, r (j m) = m) ∧ SmoothOn ⊤ u ∧
      (∀ w ∉ S, ∀ a g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → u (a * g) = u a) ∧ (∀ a b, j (c a b) = ξ a (u b) - u (a * b) + u a) ∧
      (∀ m, (j m).1 = πM m) ∧ ∀ g, (u g).1 = u₁ g :=
    ⟨πM.prod j₀, r₀.comp (.snd _ _), fun g => (u₁ g, u₀ g), fun g m => Prod.ext (by simp [hξ, hπ]) (by simp [hξ, ej₀]),
      fun m => by simp [rj₀], su₁.comp₂ su₀ Prod.mk, fun w hw a g hg => Prod.ext (lu₁ w hw a g hg) (lu₀ w hw a g hg),
      fun a b => Prod.ext (by simp [hξ, du₁]) (by simp [hξ, du₀]), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨W, _, τ, ι, q, gW, eι, eq, inj, qj, gen, univ⟩ : ∃ (W : Type) (_ : AddCommGroup W) (τ : Representation ℤ K.toSubgroup W) (ι : M →+ W)
      (q : M₁ × I₀ →+ W), Good n S τ ∧ (∀ g m, ι (ρ g m) = τ g (ι m)) ∧ (∀ g m, q (ξ g m) = τ g (q m)) ∧ Injective ι ∧ (∀ m, q (j m) = ι (k m)) ∧
      (∀ x, ∃ m f, ι m + q f = x) ∧ ∀ (a : M →+ ZMod (p ^ n)) (b : M₁ × I₀ →+ ZMod (p ^ n)), (∀ m, b (j m) = a (k m)) →
        ∃ Y : W →+ ZMod (p ^ n), (∀ m, Y (ι m) = a m) ∧ ∀ f, Y (q f) = b f := by
    obtain ⟨χ, gX, hχ⟩ := gM.prod gI
    obtain ⟨W, _, τ, q, gW, eq, ex, sur⟩ := gX.coker (ρ := ρ) ((-k).prod j) (by simp [hχ, ej, hk])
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
  obtain ⟨C, _, _, μ, s, hμ, μs, μz⟩ : ∃ (C : Type) (_ : AddCommGroup C) (_ : Finite C) (μ : C →+ σ → K.toSubgroup → M₁ × I₀) (s : C),
      (∀ x i, μ x i ∈ Z1 ξ (v i).D) ∧ (∀ i g, μ s i g = u g - j (t i g)) ∧ ∀ x, ∃ z : ℤ, ∀ i g, μ x i g = z • (u g - j (t i g)) := by
    refine ⟨AddSubgroup.zmultiples fun i g => u g - j (t i g), inferInstance, (IsOfFinAddOrder.finite_zmultiples (isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨p ^ n, NeZero.pos _, funext₂ fun _ _ => gI.tors _⟩)), AddSubgroup.subtype _, ⟨_, AddSubgroup.mem_zmultiples _⟩, ?_, fun _ _ => rfl,
      ?_⟩
    · rintro ⟨_, m, rfl⟩ i
      refine (Z1 ξ (v i).D).smul_mem m (x := fun g => u g - j (t i g)) ⟨(su.anti le_top).comp₂ (hs i) (· - j ·), fun a b ha hb => ?_⟩
      have := du a b
      simp only [ht i a b ha hb, map_add, map_sub, ej] at this ⊢
      linear_combination (norm := abel) this
    rintro ⟨_, z, rfl⟩
    exact ⟨z, fun _ _ => rfl⟩
  have dq (a b) : ι (k (c a b)) = τ a (q (u b)) - q (u (a * b)) + q (u a) := by rw [← qj, du, map_add, map_sub, eq]
  have zh : (fun g => π (q (u g))) ∈ Z1 κ ⊤ := ⟨su.comp₂ su fun a _ => π (q a), fun a b _ _ => by
    have := congrArg π (dq a b)
    rw [πι, map_add, map_sub, eπ] at this
    linear_combination (norm := abel) this⟩
  obtain ⟨H, zH, πH, x, loc⟩ := exists_lift hK hS hv dM dW dQ hu gW.unram gQ.unram eι eπ inj ex sur l (fun x i => (hL i).2 (lL x i))
    (((q.compLeft _).compLeft _).comp μ) (fun x i => z1_map (hμ x i) q eq) (by
      rintro ⟨⟨y, zy⟩, o⟩
      obtain ⟨y₁, zy₁, oy₁, m', hm⟩ := hdual y zy fun i x hx => hB' _ x ((hL i).2 hx) y (Z1_anti le_top zy.1) (hΛ _ o i x hx)
      obtain ⟨d, zd, ud, hd, pd⟩ : ∃ d ∈ Z1 ξ' ⊤, (∀ w ∉ S, ∀ g : K.toSubgroup, ↑g ∈ w.I → d g = 0) ∧
          (∀ g m, d g (j m) = B' (k m) (y g)) ∧ ∀ s i, pair (v i) .eval (μ s i) d = 0 := by
        obtain ⟨b, hb⟩ : ∃ b : M₁ × I₀ →+ ZMod (p ^ n), ∀ x, b x = B' (r x) m' := ⟨(B'.flip m').comp r, fun _ => rfl⟩
        obtain ⟨F, hF⟩ : ∃ F : M₁' →+ (M₁ × I₀ →+ ZMod (p ^ n)), ∀ z x, F z x = B₁' x.1 z :=
          ⟨(AddMonoidHom.compHom' (AddMonoidHom.fst M₁ I₀)).comp B₁'.flip, fun _ _ => rfl⟩
        have eF (g : K.toSubgroup) (z : M₁') : F (ρ₁' g z) = ξ' g (F z) := by
          refine AddMonoidHom.ext fun x => ?_
          obtain ⟨x, rfl⟩ := (ξ.apply_bijective g).2 x
          rw [show ξ' g (F z) (ξ g x) = pmul _ (F z x) from dI.equiv g _ _, hF, hF, hξ]
          exact dM₁.equiv g _ _
        have bd : (fun g => ξ' g b - b) ∈ B1 ξ' ⊤ := ⟨b, fun _ _ => rfl⟩
        have zb := B1_le_Z1 dI.right.smooth bd
        have zF : (fun g => F (y₁ g)) ∈ Z1 ξ' ⊤ := z1_map zy₁.1 F eF
        refine ⟨(fun g => ξ' g b - b) + fun g => F (y₁ g), add_mem zb zF, fun w hw g hg => ?_, fun g m => ?_, fun s i => ?_⟩
        · rw [Pi.add_apply, zy₁.2 w hw g hg, map_zero, add_zero]
          refine sub_eq_zero.2 (AddMonoidHom.ext fun f => ?_)
          have := dI.equiv g f b
          rwa [gI.unram w hw g hg, Cheb.eps_I (fun h => hw (hS.pPlaces_subset h)) hg, Units.val_one, pmul_one (.zmod n)] at this
        · have h1 (m : M) : ξ' g b (j m) = B' m (ρ' g m') := by
            obtain ⟨m, rfl⟩ := (ρ.apply_bijective g).2 m
            rw [ej, dM.equiv]
            exact (dI.equiv g _ b).trans (by show pmul _ (b (j m)) = _; rw [hb, rj])
          have hy : k' (y g) = ι' (y₁ g) + (ρ' g m' - m') := by have h := hm g trivial; dsimp only at h; rw [← h]; abel
          rw [hkB', hy, map_add, map_sub, hι', Pi.add_apply, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, h1, hb, rj, hF, jπ]
          abel
        · obtain ⟨z, hz⟩ := μz s
          rw [pair_add_right dI.toIsPairing (hμ s i) (Z1_anti le_top zb) (Z1_anti le_top zF),
            pair_eq_zero_right dI.toIsPairing (hμ s i) (B1_anti le_top bd), zero_add]
          have hx : (fun g => z • (u₁ g - πM (t i g))) ∈ L₁ i := by
            convert zsmul_mem (neg_mem (tu₁ i)) z using 1
            funext g
            simp
          rw [pair_congr (v i) (B' := B₁') (x' := fun g => z • (u₁ g - πM (t i g))) (y' := y₁) fun a b' => by
              show F (y₁ b') (μ s i a) = _
              simp only [hF, hz, Prod.smul_fst, Prod.fst_sub, uπ, jπ],
            pe₁ (v i) _ ((hL₁ i).2 hx) _ (Z1_anti le_top zy₁.1), oy₁ i _ hx, map_zero]
      choose Y Yι Yq using fun g => univ (B'.flip (y g)) (d g) (hd g)
      simp only [AddMonoidHom.flip_apply] at Yι
      refine ⟨⟨Y, ⟨(zy.1.1.comp₂ zd.1 Prod.mk).imp fun U h a g ha hg hU => AddMonoidHom.ext fun x => ?_, fun a b ha hb =>
        AddMonoidHom.ext ((τ.apply_bijective a).2.forall.2 fun x => ?_)⟩, fun w hw g hg => AddMonoidHom.ext fun x => ?_⟩, Yι, fun s i =>
        .trans (pair_congr _ fun _ _ => by exact Yq _ _) (pd s i)⟩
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

end ArtinAllFieldsProofs.EndoObstructionModPullback
