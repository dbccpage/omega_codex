import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.FiniteModules
namespace ArtinAllFields.EF.Sha
open ArtinSoluble DiscreteCohomology Dual Function AppS.SelmerObstruction Gal.Framed Filter
variable {p n : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p} {Z : Set σ}
  {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {ρ : Representation R K.toSubgroup M}

theorem finite_image {α : Type} {H : Subgroup (𝔾 p)} {f : K.toSubgroup → α} (h : SmoothOn H f) : (f '' {g | ↑g ∈ H}).Finite := by
  obtain ⟨U, h⟩ := h
  refine (Set.finite_iUnion (f := fun q : 𝔾 p ⧸ U.toSubgroup => f '' {g | ↑g ∈ H ∧ QuotientGroup.mk g.1 = q}) fun q => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← h a (a⁻¹ * b) ha.1 (H.mul_mem (H.inv_mem ha.1) hb.1) (QuotientGroup.eq.1 (ha.2.trans hb.2.symm)), mul_inv_cancel_left]
  · rintro _ ⟨a, ha, rfl⟩; exact Set.mem_iUnion.2 ⟨_, a, ⟨ha, rfl⟩, rfl⟩

theorem finite_range {α : Type} {f : K.toSubgroup → α} (h : IsLocallyConstantOfLevel S f) : (Set.range f).Finite := by simpa using finite_image (h.smoothOn ⊤)

variable (n) in
theorem uniform (hS : IsLevel K S) (U : OpenNormalSubgroup (𝔾 p)) : ∃ V : OpenNormalSubgroup (𝔾 p), ∀ f : K.toSubgroup → ZMod (p ^ n), IsLocallyConstantOfLevel S f →
    (∀ a b : K.toSubgroup, ↑a ∈ U → f (a * b) = f a + f b) → ∀ a : K.toSubgroup, ↑a ∈ V → f a = 0 := by
  let L : LimitField p := K ⊓ U.toOpenSubgroup
  let τ := Representation.trivial ℤ L.toSubgroup (ZMod (p ^ n))
  have := finite_Z1S (ρ := τ) ⟨inferInstance, fun _ => ⟨U, fun _ _ => rfl⟩, IsTorsionKilledByPow.zmod n⟩ (hS.mono (inf_le_left : L ≤ K)).toIsPrimeSet
  choose W hW using fun y : Z1S τ S => y.2.1.1
  obtain ⟨V, hV⟩ := exists_small Set.finite_univ W
  refine ⟨U ⊓ V, fun f s e a ha => ?_⟩
  have o : f 1 = 0 := by simpa using e 1 1 U.one_mem
  let i : L.toSubgroup →* K.toSubgroup := Subgroup.inclusion fun _ h => h.1
  have := hW ⟨f ∘ i, ⟨s.imp fun _ h a u _ _ m => h (i u) (.inl m) (i a), fun a b _ _ => e (i a) (i b) a.2.2⟩,
    fun w hw g hg => by simpa [o] using s.unr (u := i g) ⟨w, hw, hg⟩ 1⟩ 1 ⟨a, a.2, ha.1⟩ trivial trivial (hV _ trivial _ ha.2)
  rw [one_mul] at this
  exact this.trans o

variable (ρ) in
def Triv (H : Subgroup (𝔾 p)) (y : K.toSubgroup → M → ZMod (p ^ n)) : Prop :=
  ∃ b : M →+ ZMod (p ^ n), ∀ g : K.toSubgroup, ↑g ∈ H → ∀ m, y g (ρ g m) = pmul (eps p g : ℤ_[p]) (b m) - b (ρ g m)

variable (sρ : IsLocallyConstantOfLevel S ρ) (tors : ∀ m : M, p ^ n • m = 0)
include sρ tors

theorem exists_sub {s : Set M} (f : s.Finite) : ∃ (N : AddSubgroup M) (τ : Representation ℤ K.toSubgroup N), Good n S τ ∧ s ⊆ N ∧ ∀ g m, (τ g m).1 = ρ g m := by
  have := (f.biUnion fun m _ => finite_range (sρ.comp (· m))).to_subtype
  let N := AddSubgroup.closure (⋃ m ∈ s, Set.range fun g => ρ g m)
  have st (g) : N ≤ N.comap (ρ g).toAddMonoidHom := (AddSubgroup.closure_le _).2 <| Set.iUnion₂_subset fun m h => Set.range_subset_iff.2 fun a =>
    AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure (Set.mem_biUnion h ⟨g * a, by simp⟩))
  have t (m : N) : p ^ n • m = 0 := Subtype.ext (tors m)
  exact ⟨N, ⟨⟨fun g => (AddMonoidHom.mk' (fun m : N => (⟨ρ g m, st g m.2⟩ : N)) fun a b => Subtype.ext (map_add (ρ g) a.1 b.1)).toIntLinearMap,
      LinearMap.ext fun m => Subtype.ext (LinearMap.congr_fun ρ.map_one m.1)⟩, fun a b => LinearMap.ext fun m => Subtype.ext (LinearMap.congr_fun (ρ.map_mul a b) m.1)⟩,
    ⟨IsTorsionKilledByPow.finite (p := p) ⟨n, t⟩, fun m => (sρ.smooth m).imp fun _ h g k => Subtype.ext (h g k), t, fun w hw g hg m => Subtype.ext (sρ.trivialOn hw g hg m)⟩,
    fun m h => AddSubgroup.subset_closure (Set.mem_biUnion h ⟨1, by simp⟩), fun _ _ => rfl⟩

theorem solve_disc (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (k : M →+ M) (ek : ∀ g m, k (ρ g m) = ρ g (k m))
    (hk : ∀ y : K.toSubgroup → M →+ ZMod (p ^ n), IsLocallyConstantOfLevel S y → (∀ g h m, y (g * h) (ρ g m) = y g (ρ g m) + pmul (eps p g : ℤ_[p]) (y h m)) →
      (∀ i ∉ Z, Triv ρ (v i).D fun g => y g) → Triv ρ ⊤ fun g m => y g (k m))
    {c} (hc : c ∈ Z2 ρ ⊤) (sc : Sm₂ S c) (t : σ → K.toSubgroup → M) (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : K.toSubgroup), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ a (t i b) - t i (a * b) + t i a) :
    ∃ u, IsLocallyConstantOfLevel S u ∧ (∀ a b, k (c a b) = ρ a (u b) - u (a * b) + u a) ∧ ∀ i ∈ Z, ∃ m, ∀ g : K.toSubgroup, ↑g ∈ (v i).D → k (t i g) - u g = ρ g m - m := by
  classical
  obtain ⟨N₁, τ₁, g₁, l₁, e₁⟩ := exists_sub sρ tors (((finite_range sc.left).biUnion (t := Set.range) <|
    Set.forall_mem_range.2 fun a => finite_range (sc.right.comp (· a))).union (Set.finite_iUnion fun i => finite_image (hs i)))
  have := g₁.finite
  choose N τ g l e using fun s : Finset M => exists_sub sρ tors (s.finite_toSet.union (Set.finite_range fun m : N₁ => k m))
  choose τ' du using fun s => exists_dual (g s).isFin (g s).tors
  let κ (s) : N₁ →+ N s := (k.comp N₁.subtype).codRestrict _ fun m => l s (.inr ⟨m, rfl⟩)
  obtain ⟨s, H⟩ : ∃ s, ∀ y ∈ Z1S (τ' s) S, (∀ i ∉ Z, y ∈ B1 (τ' s) (v i).D) →
      ∃ b : N₁ →+ ZMod (p ^ n), ∀ g m, y g (κ s (τ₁ g m)) = pmul (eps p g : ℤ_[p]) (b m) - b (τ₁ g m) := by
    by_contra! H
    choose y zy ly bad using H
    let 𝒰 : Ultrafilter (Finset M) := .of atTop
    have mem (m) : ∀ᶠ s in 𝒰, m ∈ N s := Ultrafilter.of_le _ ((eventually_ge_atTop {m}).mono fun s h => l s (.inl (h (Finset.mem_singleton_self m))))
    have (b : ∀ s, N s →+ ZMod (p ^ n)) : ∃ B : M →+ ZMod (p ^ n), ∀ m, ∀ᶠ s in 𝒰, ∀ x : N s, x.1 = m → B m = b s x := by
      have this (m) : ∃ z, ∀ᶠ s in 𝒰, ∀ x : N s, x.1 = m → z = b s x :=
        Ultrafilter.eventually_exists_iff.1 ((mem m).mono fun s h => ⟨b s ⟨m, h⟩, by rintro x rfl; rfl⟩)
      choose B h using this
      refine ⟨.mk' B fun x y => ?_, h⟩
      obtain ⟨s, mx, my, a, b, c⟩ := ((mem x).and ((mem y).and ((h x).and ((h y).and (h (x + y)))))).exists
      rw [a ⟨x, mx⟩ rfl, b ⟨y, my⟩ rfl, ← map_add]; exact c _ rfl
    choose L hL using this
    have co (s a b m) : y s (a * b) (τ s a m) = y s a (τ s a m) + pmul (eps p a : ℤ_[p]) (y s b m) := by
      rw [(zy s).1.2 a b trivial trivial, AddMonoidHom.add_apply]; exact congrArg _ ((du s).equiv a m _)
    have sm : IsLocallyConstantOfLevel S fun g s => y s g := by
      obtain ⟨U, hU⟩ := id sρ
      obtain ⟨U', hU'⟩ := (PoitouTate₃.ev_tw (IsTorsionKilledByPow.zmod (p := p) n)).exists
      obtain ⟨V, hV⟩ := uniform n hS (U ⊓ U')
      refine ⟨V, fun u hu a => funext fun s => ?_⟩
      suffices y s u = 0 by simp [(zy s).1.2 a u trivial trivial, this]
      obtain hu | ⟨w, hw, hu⟩ := hu
      · refine AddMonoidHom.ext fun m => hV (y s · m) ((sm_of_mem_Z1S (zy s)).comp (· m)) (fun a b h => ?_) u hu
        have := co s a b m
        rw [show τ s a m = m from Subtype.ext (by rw [e, ← one_mul a, hU a (.inl h.1)]; simp)] at this
        exact this.trans (congrArg _ (hU' a h.2 _))
      · exact (zy s).2 w hw u hu
    obtain ⟨b, hb⟩ := hk (fun g => L (y · g)) (sm.comp L) (fun g h m => by
      obtain ⟨s, x, a, b, c⟩ := ((mem m).and ((hL (y · (g * h)) (ρ g m)).and ((hL (y · g) (ρ g m)).and (hL (y · h) m)))).exists
      rw [a _ (e s g ⟨m, x⟩), b _ (e s g ⟨m, x⟩), c ⟨m, x⟩ rfl, co]) fun i hi => by
      choose z hz using fun s => show ∃ z, _ from ly s i hi
      refine ⟨L z, fun g hg m => ?_⟩
      obtain ⟨s, x, a, b, c⟩ := ((mem m).and ((hL (y · g) (ρ g m)).and ((hL z (ρ g m)).and (hL z m)))).exists
      beta_reduce
      rw [a _ (e s g ⟨m, x⟩), b _ (e s g ⟨m, x⟩), c ⟨m, x⟩ rfl, hz s g hg, AddMonoidHom.sub_apply]
      exact congrArg (· - _) ((du s).equiv g _ _)
    obtain ⟨s, h⟩ := (sm.eventually (l := (𝒰 : Filter (Finset M))) (fun z s => ∀ m : N₁, L z (k m) = z s (κ s m))
      fun g => eventually_all.2 fun m => (hL (y · g) (k m)).mono fun s h => h _ rfl).exists
    obtain ⟨g, m, n⟩ := bad s (b.comp N₁.subtype)
    exact n ((h g _).symm.trans (by simpa [e₁] using hb g trivial m))
  obtain ⟨r, hr⟩ : ∃ r : M → N₁, ∀ m ∈ N₁, (r m).1 = m := ⟨fun m => if h : m ∈ N₁ then ⟨m, h⟩ else 0, fun m h => by simp [h]⟩
  have rc (a b) := hr (c a b) (l₁ (.inl (Set.mem_biUnion (Set.mem_range_self a) (Set.mem_range_self b))))
  have rt (i) (a : K.toSubgroup) (h : ↑a ∈ (v i).D) := hr (t i a) (l₁ (.inr (Set.mem_iUnion.2 ⟨i, a, h, rfl⟩)))
  have eκ (m) : (κ s m).1 = k m := rfl
  have bz {H} := B1_le_Z1 (H := H) (g s).smooth
  obtain ⟨u, su, lu, d, loc⟩ := map_obstruction hK hS hv g₁ (g s) (du s) (fun i => if i ∈ Z then B1 (τ s) (v i).D else Z1 (τ s) (v i).D)
    (fun i => by split_ifs <;> simp [bz]) (κ s) (fun g m => Subtype.ext (by rw [e, eκ, eκ, e₁, ek]))
    (fun y z o => H y z fun i hi => mem_B1_of_pair (du s).flip (Z1_anti le_top z.1) fun x hx => by
      rw [pair_flip (du s).toIsPairing hx (Z1_anti le_top z.1), o i x (by rwa [if_neg hi]), neg_zero])
    (c := fun a b => r (c a b)) ⟨(sc.comp r).smoothOn _, fun a b d x y z => Subtype.ext (by simpa [e₁, rc] using hc.2 a b d x y z)⟩
    (fun _ => (sc.comp r).unram _) (fun i a => r (t i a)) (fun i => (hs i).comp₂ (hs i) fun m _ => r m)
    fun i a b x y => Subtype.ext (by simpa [e₁, rc, rt i a x, rt i b y, rt i (a * b) (mul_mem x y)] using ht i a b x y)
  refine ⟨fun a => u a, (IsLocallyConstantOfLevel.of su lu).comp _, fun a b => by simpa [eκ, rc, e] using congrArg Subtype.val (d a b), fun i hi => ?_⟩
  have := loc i
  rw [if_pos hi] at this
  obtain ⟨m, h⟩ := this
  exact ⟨m, fun g hg => by simpa [eκ, rt i g hg, e] using congrArg Subtype.val (h g hg)⟩

end ArtinAllFields.EF.Sha
