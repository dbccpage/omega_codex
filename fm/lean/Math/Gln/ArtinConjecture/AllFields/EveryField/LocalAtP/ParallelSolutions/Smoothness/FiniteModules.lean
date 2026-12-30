import Gln.ArtinConjecture.AllFields.Selmer.Obstruction.Main
import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
namespace ArtinAllFields.EF.Sha
open ArtinSoluble DiscreteCohomology Dual Function AppS.SelmerObstruction
variable {p n : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {M M₁ M' : Type} [AddCommGroup M'] [Module ℤ M'] [AddCommGroup M] [AddCommGroup M₁] {ρ₁ : Representation ℤ K.toSubgroup M₁}
  {ρ : Representation ℤ K.toSubgroup M} {ρ' : Representation ℤ K.toSubgroup M'} {B' : M →+ M' →+ ZMod (p ^ n)}

theorem map_obstruction (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (g₁ : Good n S ρ₁) (gM : Good n S ρ)
    (dM : IsDual ρ ρ' B') (L : σ → Submodule ℤ (K.toSubgroup → M)) (hL : ∀ i, B1 ρ (v i).D ≤ L i ∧ L i ≤ Z1 ρ (v i).D) (k : M₁ →+ M)
    (ek : ∀ g m, k (ρ₁ g m) = ρ g (k m)) (hk : ∀ y ∈ Z1S ρ' S, (∀ i, ∀ x ∈ L i, pair (v i) B' x y = 0) →
      ∃ b : M₁ →+ ZMod (p ^ n), ∀ g m, B' (k (ρ₁ g m)) (y g) = pmul (eps p g : ℤ_[p]) (b m) - b (ρ₁ g m))
    {c : K.toSubgroup → K.toSubgroup → M₁} (hc : c ∈ Z2 ρ₁ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (t : σ → K.toSubgroup → M₁)
    (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ₁ a (t i b) - t i (a * b) + t i a) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, k (c a b) = ρ a (u b) - u (a * b) + u a) ∧ ∀ i, k ∘ t i - u ∈ L i := by
  obtain ⟨Λ, _, _, l, lL, hΛ⟩ := exists_finite (v := v) hS dM L
  obtain ⟨I, _, ξ, j, r, u, gI, ej, rj, su, lu, du⟩ := g₁.efface hS hc hl
  obtain ⟨W, _, τ, ι, q, gW, eι, eq, inj, qj, gen, univ⟩ : ∃ (W : Type) (_ : AddCommGroup W) (τ : Representation ℤ K.toSubgroup W) (ι : M →+ W)
      (q : I →+ W), Good n S τ ∧ (∀ g m, ι (ρ g m) = τ g (ι m)) ∧ (∀ g m, q (ξ g m) = τ g (q m)) ∧ Injective ι ∧ (∀ m, q (j m) = ι (k m)) ∧
      (∀ x, ∃ m f, ι m + q f = x) ∧ ∀ (a : M →+ ZMod (p ^ n)) (b : I →+ ZMod (p ^ n)), (∀ m, b (j m) = a (k m)) →
        ∃ Y : W →+ ZMod (p ^ n), (∀ m, Y (ι m) = a m) ∧ ∀ f, Y (q f) = b f := by
    obtain ⟨χ, gX, hχ⟩ := gM.prod gI
    obtain ⟨W, _, τ, q, gW, eq, ex, sur⟩ := gX.coker (ρ := ρ₁) ((-k).prod j) (by simp [hχ, ej, ek])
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
  have dq (a b) : ι (k (c a b)) = τ a (q (u b)) - q (u (a * b)) + q (u a) := by rw [← qj, du, map_add, map_sub, eq]
  have zh : (fun g => π (q (u g))) ∈ Z1 κ ⊤ := ⟨su.comp₂ su fun a _ => π (q a), fun a b _ _ => by
    have := congrArg π (dq a b)
    rw [πι, map_add, map_sub, eπ] at this
    linear_combination (norm := abel) this⟩
  obtain ⟨H, zH, πH, x, loc⟩ := exists_lift hK hS hv dM dW dQ gM.unram gW.unram gQ.unram eι eπ inj ex sur l (fun x i => (hL i).2 (lL x i))
    (((q.compLeft _).compLeft _).comp μ) (fun x i => z1_map (hμ x i) q eq) (by
      rintro ⟨⟨y, zy⟩, o⟩
      obtain ⟨m', hm⟩ := hk y zy (hΛ ⟨y, zy⟩ o)
      obtain ⟨d, bd, ud, hd⟩ : ∃ d ∈ B1 ξ' ⊤, (∀ w ∉ S, ∀ g : K.toSubgroup, ↑g ∈ w.I → d g = 0) ∧ ∀ g m, d g (j m) = B' (k m) (y g) := by
        let b := m'.comp r
        refine ⟨fun g => ξ' g b - b, ⟨b, fun _ _ => rfl⟩, fun w hw g hg => sub_eq_zero.2 (AddMonoidHom.ext fun f => ?_), fun g m => ?_⟩
        · have := dI.equiv g f b
          rwa [gI.unram w hw g hg, Cheb.eps_I (fun h => hw (hS.pPlaces_subset h)) hg, Units.val_one, pmul_one (.zmod n)] at this
        obtain ⟨m, rfl⟩ := (ρ₁.apply_bijective g).2 m
        rw [hm, AddMonoidHom.sub_apply]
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

end ArtinAllFields.EF.Sha
