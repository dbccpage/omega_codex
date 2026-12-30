import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.TorsionCount
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem lower_step (E : Cf p) (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) (m ν C : ℕ) (hνm : ν ≤ m)
    [Finite (IntegersModPrimePow₃ E m)] [Finite (IntegersModPrimePow₃ E ν)]
    (hν : ∀ x : Mx E m, (∀ g ∈ Gal F, am E δ r₀ m g x = x) → (p : IntegersModPrimePow₃ E m) ^ ν • x = 0)
    (Sz : Set (G → Mx E m)) (hfin : Sz.Finite) (hS : Sz.ncard ≤ C * Nat.card (Mx E m)) (z : G → Mx E m)
    (hmem : ∀ j : ℕ, ∀ b ∈ LocalCoboundaries (fun g => am E δ r₀ m g) (Gal F), j • z + b ∈ Sz) :
    ∃ j, 1 ≤ j ∧ j ≤ C * Nat.card (Mx E ν) ∧ j • z ∈ LocalCoboundaries (fun g => am E δ r₀ m g) (Gal F) := by
  set B := LocalCoboundaries (fun g => am E δ r₀ m g) (Gal F)
  let f : Mx E m →+ (G → Mx E m) := AddMonoidHom.mk' (fun x => cut (Gal F) (fun g => am E δ r₀ m g x - x))
    fun x y => by funext g; by_cases h : g ∈ Gal F <;> simp [cut, h]; abel
  have hB : B = f.range := rfl
  have hker : Nat.card f.ker ≤ Nat.card (Mx E ν) := by
    refine le_trans ?_ (card_tors E m ν hνm)
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1, hν x.1 fun g hg => ?_⟩) fun x y h => ?_
    · have := congrFun (AddMonoidHom.mem_ker.1 x.2) g
      simp only [AddMonoidHom.mk'_apply, cut, if_pos hg, Pi.zero_apply, f] at this
      exact sub_eq_zero.1 this
    · exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have e := card_ker_mul f
  have hBfin : Finite B := by
    rw [hB]; exact Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hlt : Sz.ncard < (C * Nat.card (Mx E ν) + 1) * Nat.card B := by
    calc Sz.ncard ≤ C * Nat.card (Mx E m) := hS
      _ = C * (Nat.card f.ker * Nat.card B) := by rw [e, ← hB]
      _ ≤ C * (Nat.card (Mx E ν) * Nat.card B) := by gcongr
      _ < _ := by nlinarith
  exact count_low Sz hfin z B _ hlt fun j _ b hb => hmem j b hb

theorem continuousUnramifiedOutside_cut {Y : Type} [Zero Y] {F : Fld} {S : Ideal Zb → Prop} {f : G → Y} (h : C1S F S f) :
    C1S F S (cut (Gal F) f) := by
  obtain ⟨N, hN, hf⟩ := h
  refine ⟨N, hN, fun g hg u hu => ?_⟩
  simp only [cut, if_pos hg, if_pos ((Gal F).mul_mem hg (Subgroup.mem_inf.1 hu).1)]
  exact hf g hg u hu

theorem isContinuousIntegralCocycle_mono {E : Cf p} {δ : Qb} {r₀ : Rep p (OE E)} {H H' : Subgroup G} (hH : H ≤ H')
    {z : G → Matrix (Fin p) (Fin p) (OE E)} (h : IsContinuousIntegralCocycle E δ r₀ H' z) : IsContinuousIntegralCocycle E δ r₀ H z :=
  ⟨fun g hg k hk => h.1 g (hH hg) k (hH hk), fun m => smoothCochain_mono₂ hH (h.2 m)⟩

theorem mem_selmerCocycles (E : Cf p) (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) (V : Finset (Ideal Zb)) (m : ℕ)
    (ha1 : ∀ x, am E δ r₀ m 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, am E δ r₀ m (g * h) x = am E δ r₀ m g (am E δ r₀ m h x))
    (hac : C1S F (fun P => (p : Zb) ∈ P) (fun g => am E δ r₀ m g)) (d : Ideal Zb → ℕ)
    (w : ∀ P, Fin (d P) → G → Matrix (Fin p) (Fin p) (OE E))
    (hw : ∀ P ∈ V, (∀ i, IsContinuousIntegralCocycle E δ r₀ (loc F P) (w P i) ∧ cut (loc F P) (w P i) = w P i) ∧
      ∀ x, cut (loc F P) (fun g => aO E δ r₀ g x - x) ∈ Submodule.span (OE E) (Set.range (w P)))
    (hCB : ∀ P ∈ V, ∀ z, IsContinuousIntegralCocycle E δ r₀ (loc F P) z → IsCrystallineCocycle E r₀ F P z →
      cut (loc F P) z ∈ Submodule.span (OE E) (Set.range (w P)))
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (hzcut : cut (Gal F) z = z) (hzcoc : IsContinuousIntegralCocycle E δ r₀ (Gal F) z)
    (hzc1s : C1S F (fun P => (p : Zb) ∈ P) (red E m z)) (hzcrys : ∀ P ∈ V, IsCrystallineCocycle E r₀ F P z) :
    ∀ j : ℕ, ∀ b ∈ LocalCoboundaries (fun g => am E δ r₀ m g) (Gal F),
      j • red E m z + b ∈ TorsionSelmerCocycles p F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P)) := by
  intro j b hb
  have hbo := (localCoboundaries_cocycle_and_coboundary_mem (fun g => am E δ r₀ m g) F (Gal F) le_rfl ha1 hmul hac).1 b hb
  have hz1 := z1_red E δ r₀ m (Gal F) hzcoc.1
  obtain ⟨x, rfl⟩ := hb
  refine ⟨fun g hg h hh => ?_, ?_, ?_, fun P hP => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hz1 g hg h hh, hbo.1 g hg h hh, map_add, map_nsmul, smul_add]
    abel
  · exact continuousUnramifiedOutside_map_binary (fun u v => j • u + v) hzc1s (continuousUnramifiedOutside_cut (continuousUnramifiedOutside_map (fun f : Mx E m →+ Mx E m => f x - x) hac))
  · funext g; by_cases h : g ∈ Gal F
    · simp [cut, h]
    · have hz0 : z g = 0 := by rw [← hzcut]; simp [cut, h]
      simp [cut, h, ArtinGalois.Sel.red, hz0]
  · have h1 : cut (loc F P) (red E m z) ∈ ReducedSpan E m (w P) := by
      rw [← red_cut]
      exact red_span E m (w P) (hCB P hP z (isContinuousIntegralCocycle_mono inf_le_right hzcoc) (hzcrys P hP))
    have h2 := (localCondition_cocycle_and_coboundary_mem E δ r₀ F P m (w P) (hw P hP).1 (hw P hP).2).2 x
    have e : cut (loc F P) (j • red E m z + (AddMonoidHom.mk' (fun x => cut (Gal F)
        (fun g => am E δ r₀ m g x - x)) (fun x y => by funext g; by_cases h : g ∈ Gal F <;> simp [cut, h]; abel)) x) =
        j • cut (loc F P) (red E m z) + cut (loc F P) (fun g => am E δ r₀ m g x - x) := by
      funext g; by_cases h : g ∈ loc F P
      · simp [cut, h, (Subgroup.mem_inf.1 h).2]
      · simp [cut, h]
    rw [e]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h1 j) h2

end ArtinGaloisProofs.AdjointSelmerVanishing
