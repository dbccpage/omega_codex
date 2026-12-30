import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield CentralizerFixesRootsOfUnity)
open AbsoluteGrothendieck.L0 (Qb)
theorem image_localRing_eq_of_inertial {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} (fl : CentralizerFixesRootsOfUnity T) (na : IsNonarchimedean v)
    (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (xm : x ∈ fx (Qb p) T.af ⊤) (dx : D x = 1) (gd : Gd v D (fx (Qb p) T.af ⊤) x) {W₀ : ValuationSubring T.KK} (pt : IsSpecialFibrePoint₂ p v W₀) {N : Subfield T.KK} (md : IsModelSubfield T N)
    (nu : IsUnramifiedSubfield p v N) (xN : x ∈ N) {σ : RingAut T.KK} (m : σ ∈ B.InertialCentralizer T N ∅) : σ '' ModelLocalRing (fx (Qb p) T.af ⊤) x W₀ = ModelLocalRing (fx (Qb p) T.af ⊤) x W₀ := by
  suffices H : ∀ σ ∈ B.InertialCentralizer T N ∅, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W₀, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W₀ from Set.Subset.antisymm (Set.image_subset_iff.2 (H σ m)) fun a o => ⟨_, H _ (inv_mem m) a o, σ.apply_symm_apply a⟩
  clear m σ
  rintro σ m a ⟨y, yW, e, b, mb, o, ma⟩
  obtain ⟨g, hg⟩ := (B.inertialCentralizerLemma_holds p Y T N md ∅).1 σ m
  have cm : ∀ d a, T.af d (σ a) = σ (T.af d a) := fun d a => DFunLike.congr_fun (m.1 _ ⟨d, rfl⟩) a
  have σx : σ x = x := m.2 ⟨x, .inl (.inl xN)⟩
  have σy : σ y = y := by rcases e with rfl | rfl; exacts [σx, by rw [map_inv₀, σx]]
  have gn : ∀ c, ‖c‖ ≤ 1 → ‖g c‖ ≤ 1 := fun c l => by simpa using (IsUltrametricDist.norm_add_le_max _ c).trans (max_le ((hg c).2 l).le l)
  have ch : ∀ a ∈ ModelChart (fx (Qb p) T.af ⊤) y, σ a ∈ ModelChart (fx (Qb p) T.af ⊤) y := fun a m => ⟨(tower_mem_fixedField_top_iff T _).2 fun d => by rw [cm, (tower_mem_fixedField_top_iff T a).1 m.1], m.2.map_of_comp_eq (σ.toRingHom.restrict _ _ ((Subring.closure_le (t := (Subring.closure _).comap σ.toRingHom)).2 (by
    rintro _ (rfl | ⟨c, l, rfl⟩) <;> apply Subring.subset_closure
    exacts [.inl σy, .inr ⟨_, gn c l, (hg c).1.symm⟩]))) σ.toRingHom rfl⟩
  obtain ⟨⟨B₀, n1⟩, n2, nm⟩ := id md
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have H := ((A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x fl na cv xm dx ⊤ gd).2 x (.inl rfl)).1
  have rs := (abv_map_sub_self_lt_one_of_fixes_tame_roots H n2 (fun c => n1.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))) xN Y.odd nu).2 (AlgEquiv.ofRingEquiv (f := σ) fun c => m.2 ⟨c.1, .inl (.inl c.2)⟩)
    (fun c t => m.2 ⟨_, .inr ⟨c, t, rfl⟩⟩) b mb.1 (pt.1 b ((W₀.valuation_le_one_iff b).1 o.le))
  refine ⟨y, yW, e, σ b, ch b mb, ?_, map_mul σ a b ▸ ch _ ma⟩
  rw [show σ b = b + (σ b - b) by ring, ← o]
  exact Valuation.map_add_eq_of_lt_left _ (o.symm ▸ valuation_lt_one_of_abv_lt_one pt rs)
end ProPGrothendieck.CurveTowers.V
