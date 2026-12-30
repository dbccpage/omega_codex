import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

theorem ZC_holds : GaugeChainBound := by
  classical
  intro Bs B L _ ι A _ K σ E hg hd
  have dir : Directed (· ≤ ·) K := fun a b => by
    obtain ⟨c, hc⟩ := hd a b
    exact ⟨c, (hc a (by simp)).1, (hc b (by simp)).1⟩
  have mem : ∀ x : (⨆ a, K a : Subfield L), ∃ a, x.1 ∈ K a := fun x => (Subfield.mem_iSup_of_directed dir).1 x.2
  choose ix hix using mem
  have fin : ∀ (κ : Type) [Finite κ] (f : κ → (⨆ a, K a : Subfield L)), ∃ c, ∃ f' : κ → K c,
      ∀ k, Subfield.inclusion (le_iSup K c) (f' k) = f k := fun κ _ f => by
    obtain ⟨c, hc⟩ := dir.finite_le fun k => ix (f k)
    exact ⟨c, fun k => ⟨_, hc k (hix _)⟩, fun _ => rfl⟩
  have con : ∀ c (x : K c), σ (ix (Subfield.inclusion (le_iSup K c) x)) ⟨_, hix _⟩ = σ c x := fun c x => by
    obtain ⟨e, he⟩ := hd c (ix (Subfield.inclusion (le_iSup K c) x))
    obtain ⟨h1, e1, -⟩ := he c (by simp)
    obtain ⟨h2, e2, -⟩ := he _ (.inr rfl)
    rw [← e1, ← e2]; rfl
  obtain ⟨a0⟩ := ‹Nonempty A›
  let σ' : (⨆ a, K a : Subfield L) →+* ℂ :=
    { toFun := fun x => σ (ix x) ⟨_, hix x⟩
      map_one' := (con a0 1).trans (map_one _)
      map_zero' := (con a0 0).trans (map_zero _)
      map_mul' := fun x y => by
        obtain ⟨c, f, hf⟩ := fin _ ![x, y]
        obtain rfl : _ = x := hf 0
        obtain rfl : _ = y := hf 1
        rw [con, con]; exact (con c (f 0 * f 1)).trans (map_mul _ _ _)
      map_add' := fun x y => by
        obtain ⟨c, f, hf⟩ := fin _ ![x, y]
        obtain rfl : _ = x := hf 0
        obtain rfl : _ = y := hf 1
        rw [con, con]; exact (con c (f 0 + f 1)).trans (map_add _ _ _) }
  have hσ : ∀ c, σ'.comp (Subfield.inclusion (le_iSup K c)) = σ c := fun c => RingHom.ext (con c)
  let On : ∀ {I : Type}, A → M I → Prop := fun {I} a x => ∃ s : I ↪ K a, x = pt (ι.comp (K a).subtype) s
  have ex : ∀ I : Type, ∃ e : G (M I) →ₜ* G (M I), Finite I → ∀ a x y, On a x → On a y →
      Set.EqOn (E a I) e (P x y) := by
    intro I
    by_cases hI : Finite I
    swap
    · exact ⟨1, fun h => absurd h hI⟩
    have cons : ∀ a b (x y : M I), On a x → On a y → On b x → On b y → Set.EqOn (E a I) (E b I) (P x y) := by
      rintro a b _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨s', e1⟩ ⟨t', e2⟩ p hp
      obtain ⟨c, hc⟩ := hd a b
      obtain ⟨_, -, g1⟩ := hc a (by simp)
      obtain ⟨_, -, g2⟩ := hc b (by simp)
      exact (g1 I s t hp).trans (g2 I s' t' (e1 ▸ e2 ▸ hp)).symm
    obtain ⟨n, hn⟩ := exists_injective_nat I
    let o : M I := mk ⟨fun i => (n i : ℂ), fun i j h => hn (Nat.cast_injective h)⟩
    have oo : ∀ a, On a o := fun a => by
      have := (ι.comp (K a).subtype).charZero
      exact ⟨⟨fun i => (n i : K a), fun i j h => hn (Nat.cast_injective h)⟩,
        congrArg mk (Subtype.ext (funext fun i => (map_natCast (ι.comp (K a).subtype) (n i)).symm))⟩
    have := (Bs.cn I).2.1
    let t : M I → G (M I) := fun x => cls (PathConnectedSpace.somePath o x)
    have ht : ∀ x, t x ∈ P o x := fun x => cls_mem _
    have hu : ∀ x : M I, ∃ u, ∀ a, On a x → u = E a I (t x) := fun x => by
      by_cases h : ∃ b, On b x
      · obtain ⟨b, hb⟩ := h
        exact ⟨_, fun a ha => cons b a o x (oo b) hb (oo a) ha (ht x)⟩
      · exact ⟨1, fun a ha => absurd ⟨a, ha⟩ h⟩
    choose u hu using hu
    refine ⟨gauge (E a0 I) fun x => u x * (E a0 I (t x))⁻¹, fun _ a x y hx hy p hp => ?_⟩
    have := cons a0 a o o (oo _) (oo _) (oo _) (oo _) (P.mul (P.mul (P.inv (ht y)) hp) (ht x))
    simp only [map_mul, map_inv] at this
    rw [gauge_P _ _ hp, hu x a hx, hu y a hy]
    calc _ = E a I (t y) * ((E a I (t y))⁻¹ * E a I p * E a I (t x)) * (E a I (t x))⁻¹ := by group
      _ = _ := by rw [← this]; group
  choose E' hE using ex
  let em : ∀ c, K c ↪ (⨆ a, K a : Subfield L) := fun c => ⟨_, (Subfield.inclusion (le_iSup K c)).injective⟩
  have lift : ∀ {I : Type} c (s : I ↪ (⨆ a, K a : Subfield L)) (f : I → K c),
      (∀ k, Subfield.inclusion (le_iSup K c) (f k) = s k) → ∃ s' : I ↪ K c, s = s'.trans (em c) :=
    fun c s f h => ⟨⟨f, fun i j e => s.injective (by rw [← h, ← h, e])⟩, Function.Embedding.ext fun k => (h k).symm⟩
  have two : ∀ (I : Type) [Finite I] (s t : I ↪ (⨆ a, K a : Subfield L)), ∃ c, ∃ s' t' : I ↪ K c,
      s = s'.trans (em c) ∧ t = t'.trans (em c) := fun I _ s t => by
    obtain ⟨c, f, hf⟩ := fin _ (Sum.elim s t)
    obtain ⟨s', e1⟩ := lift c s _ fun k => hf (.inl k)
    obtain ⟨t', e2⟩ := lift c t _ fun k => hf (.inr k)
    exact ⟨c, s', t', e1, e2⟩
  have hg' : ∀ c, Good (ι.comp (K c).subtype) (σ'.comp (Subfield.inclusion (le_iSup K c))) (E c) B :=
    fun c => (hσ c).symm ▸ hg c
  refine ⟨σ', E', ⟨⟨fun I hI s t => ?_, fun I hI s => ?_, fun I J hI j s t p hp => ?_⟩, ?_⟩,
    fun a => ⟨hσ a, fun I hI s t => hE I hI a _ _ ⟨s, rfl⟩ ⟨t, rfl⟩⟩⟩
  · obtain ⟨c, s, t, rfl, rfl⟩ := two I s t
    exact ((hg' c).1.bij I s t).congr (hE I hI c _ _ ⟨s, rfl⟩ ⟨t, rfl⟩)
  · obtain ⟨c, s, -, rfl, -⟩ := two I s s
    obtain ⟨w, hw, H⟩ := (hg' c).1.cl I s
    exact ⟨w, hw, fun g m => (hE I hI c _ _ ⟨s, rfl⟩ ⟨s, rfl⟩ (mem_Pi.1 m)).symm.trans (H g m)⟩
  · obtain ⟨c, s, t, rfl, rfl⟩ := two I s t
    rw [← hE I hI c _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ hp, ← hE J (Finite.of_injective j j.injective) c _ _ ⟨j.trans s, rfl⟩
      ⟨j.trans t, rfl⟩ (P.map (fg j) hp)]
    exact (hg' c).1.forgetAux I J j s t p hp
  intro I J hI hJ _ S h dg l l' r r' u v x y x' y' a1 a2 a3 a4 p hp p' hp' e
  obtain ⟨c, f, hf⟩ := fin (I ⊕ Bool ⊕ J ⊕ J) (Sum.elim S (Sum.elim (fun b => cond b u v)
    (Sum.elim (fun j => (h j).coeff 1) fun j => (h j).coeff 0)))
  obtain ⟨S, rfl⟩ := lift c S _ fun k => hf (.inl k)
  obtain rfl : _ = u := hf (.inr (.inl true))
  obtain rfl : _ = v := hf (.inr (.inl false))
  let h' : J → (K c)[X] := fun j => C (f (.inr (.inr (.inl j)))) * X + C (f (.inr (.inr (.inr j))))
  have eh : ∀ j, h j = (h' j).map (Subfield.inclusion (le_iSup K c)) := fun j => by
    rw [eq_X_add_C_of_natDegree_le_one (dg j)]
    simp only [h', Polynomial.map_add, Polynomial.map_mul, map_C, map_X]
    rw [hf (.inr (.inr (.inl j))), hf (.inr (.inr (.inr j)))]; rfl
  simp only [eh, eval₂_map] at r r'
  have o1 : ∀ (w : K c) (z : PuncturedLine (cf (ι.comp (K c).subtype) S)), z.1 = ι.comp (K c).subtype w →
      On c (inc _ z) ∧ On c (l z) := fun w z hz => by
    have e1 : ∀ o : Option I, ι.comp (K c).subtype (o.elim w S) = (lineToConf _ z).1 o := fun o => by
      cases o; exacts [hz.symm, rfl]
    obtain ⟨b, e2, e3⟩ := r z
    have e4 : ∀ j, ι.comp (K c).subtype ((h' j).eval w) = b.1 j := fun j => by
      rw [e2, ← eval₂_at_apply, ← hz]; rfl
    exact ⟨⟨⟨fun o => o.elim w S, fun i j t => (lineToConf _ z).2 (by rw [← e1, ← e1]; exact congrArg _ t)⟩,
      congrArg mk (Subtype.ext (funext fun o => (e1 o).symm))⟩,
      ⟨⟨fun j => (h' j).eval w, fun i j t => b.2 (by rw [← e4, ← e4]; exact congrArg _ t)⟩,
      e3.trans (congrArg mk (Subtype.ext (funext fun o => (e4 o).symm)))⟩⟩
  rw [← hE J hJ c _ _ (o1 _ x a1).2 (o1 _ y a2).2 (P.map l hp)]
  exact (hg' c).2 I J S h' (fun j => natDegree_linear_le) l l' r r' _ _ x y x' y' a1 a2 a3 a4 p hp p' hp'
    ((hE _ inferInstance c _ _ (o1 _ x a1).1 (o1 _ y a2).1 (P.map (inc _) hp)).trans e)

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
