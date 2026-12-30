import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.BoundaryFibres
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing R.Divides Free
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)
  {L : D.Layer} {Q : Finset D.Probe} {m : ℕ} {C : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] [Algebra (BoundaryRing D X.Λ) C]
  [IsScalarTower (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ) C] {η : D.GK →* C} {x : PrimeSpectrum (BoundaryRing D X.Λbar)}

attribute [local instance] Moduli.isCompleteNoetherianLocal_iwasawa in
theorem rk_le_card (hQ : L.Sufficient (under x) Q) : rk D.toR ≤ Q.card := by
  generalize under x = y at hQ
  obtain ⟨k, _, _, z⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra (Iwasawa X.Λbar D.Γ) k), ∀ a, algebraMap _ k a = 0 → a ∈ y.asIdeal :=
    ⟨y.asIdeal.ResidueField, inferInstance, inferInstance, fun _ => Ideal.algebraMap_residueField_eq_zero.1⟩
  obtain ⟨_, H⟩ := ctx hQ.inU z
  simpa [Free.rk_eq] using (finrank_comap_Fl_top (j := ⟨1, 1, 1⟩) (b := false) H hQ rfl).ge.trans (Submodule.finrank_le _)

variable [Fintype (D.GK ⧸ L.sub)]

theorem Split.annihilates (hQ : L.Sufficient (under x) Q) (s) {z} (h : Annihilates (Y.W true) L.sub Q m z) :
    Annihilates (P.W s) L.sub Q m fun i g => algebraMap _ (BoundaryRing D X.Λ) (z i g) := by
  have q := (hQ.of_le le_top).anti bot_le
  have a := R.Setting.Layer.isAnticyclotomic_top (D := D.toR)
  obtain ⟨Z, c⟩ := Y.atlas true (safeAt a q) a (.inr (under_bot (X := X) ▸ R_harmless)) q
  exact annihilates_map (toBoundaryRing X) toBoundaryRing_alg rfl c q.simple (fun s => Cube.mem_layers_bot.2 ⟨le_top, s⟩)
    (fun _ a b => (P.between s a b q).2) hQ.splits h

theorem Split.exists_whole (hl : Y.relabel.lam = 1) (hL : L.Admissible X.n) (hQ : L.Sufficient (under x) Q)
    (hm : algebraMap _ C ((boundaryRingReduction X).u ^ m) = 0) (hf : ∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (algebraMap _ C t))
    (hη : ∀ g ∈ L.sub, η g = 1) {b} (hb : ∀ g, IsNilpotent (η g - D.branch C b g)) :
    ∃ l : Bool → Fin (rk D.toR) → _, (∀ s i, Annihilates (P.W s) L.sub Q m (l s i)) ∧
      Free.rows (Y.W false) L.sub Q m η ≤ Free.rows (Y.W true) L.sub Q m η ⊔ ⨆ s, .span C (.range fun i => Free.blk η (l s i)) ∧
      ∀ L₀ ∈ Cube.layers ⊤ Q (Cube.harmlessSet (under x)), L ≤ L₀ → (∀ g ∈ L₀.sub, η g = 1) →
        ∃ x₀ : Fin (Q.card - rk D.toR) → Q ⊕ Q → C, Free.rows (Y.W true) L.sub Q m η ≤ .span C (.range x₀) ∧
          ∀ s (e : Q ≃ Fin (Q.card - rk D.toR) ⊕ Fin (rk D.toR)), ∃ J,
            IsUnit (complementaryMinor (.of fun q => (e q).elim x₀ fun i => Free.blk η (l s i)) (Charts.sel J)) := by
  obtain ⟨B, ⟨a, -⟩, le, un⟩ := hL
  have s := hQ.of_le le
  have mem : L ∈ Cube.layers B Q (Cube.harmlessSet (under x)) := ⟨le, hQ.splits, fun w h => un w fun a => h (.inl a)⟩
  have sY (w) {B M : D.Layer} (a : B.IsAnticyclotomic₂) (le : L ≤ B) (h : M ∈ Cube.layers B Q (Cube.harmlessSet (under x))) :
      (Y.W w).SplitOn B.sub M.sub Q ((under x).asIdeal.comap (X.reduction D.Γ).π).primeCompl :=
    (Y.atlas w (safeAt a (hQ.of_le le)) a (.inr R_harmless) (hQ.of_le le)).elim fun _ c => c.splitOn hQ.simple h
  have F := fib (k := (x.asIdeal.comap (boundaryRingReduction X).π).ResidueField) (x := x) P (fun _ => Ideal.algebraMap_residueField_eq_zero) hl a s b
  obtain ⟨l, an, z, H⟩ := F.main (N := L.sub) (χ := sign D.toR _ b) (η := η) (fun g => D.map_branch _ b g) rfl
    (by rw [Ideal.mem_comap, (boundaryRingReduction X).π_u]; exact zero_mem _) (by intro t h; rw [Ideal.mem_comap, boundaryRing_pi_algebraMap]; exact h) (fun _ h => le h) (fun _ h => B.le_Kω h)
    Red.relIndex_Kω (fun _ h => congrArg Units.val (D.branch_Kω _ h)) (sY true a le mem) (sY false a le mem)
    (fun t => (P.atlas t x (safeAt a s) a s).elim fun _ c => c.1.splitOn hQ.simple mem)
    (R.Bundle.Family.bundle_mono fun M Q _ h => ⟨h.1, Y.le M Q h.2.1, h.2.2⟩) (push_mem_lattice_boundary P s) hm hf hη
    fun g => by convert hb g using 2; exact D.map_branch _ b g
  exact ⟨l, an, z, fun M h le => H M.sub (sY true R.Setting.Layer.isAnticyclotomic_top le_top h) (fun _ h => le h) fun _ h => M.le_Kω h⟩

end ArtinSoluble.L.Rep
