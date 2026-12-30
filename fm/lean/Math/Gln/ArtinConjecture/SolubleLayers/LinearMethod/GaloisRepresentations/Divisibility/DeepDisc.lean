import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.LargeModuli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FirstKuriharaNumber
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.DiscCommutativeAlgebra
noncomputable section
namespace ArtinSoluble.L.Rep.DeepPrimes
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  {S T : Lev D.K} {θ : Sys D Λ} {v w : Place p} {φ γ : D.GK}

open Fix.AA in
theorem disc_of_chars (𝔫 : Ideal (𝔸 D.B Λ S)) [𝔫.IsPrime] (le : (S.edge D.B).𝕀 Λ ≤ 𝔫)
    (a b : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]) (unr : ∀ w ∈ pPlaces p, ∀ g : D.GK, ↑g ∈ w.I → a (toCl _ _ g) = 1)
    (hφ : (univ D.B Λ S φ).1 - 1 ∈ 𝔫 ∧ a (toCl _ _ φ) = .ofAdd 1 ∧ b (toCl _ _ φ) = 1)
    (hγ : (univ D.B Λ S γ).1 - 1 ∈ 𝔫 ∧ a (toCl _ _ γ) = 1 ∧ b (toCl _ _ γ) = .ofAdd 1) :
    ∃ (o : AddValuation (𝔸 D.B Λ S) ℕ∞) (d : Fix.Disc o φ), o (univ D.B Λ S φ - 1) = 1 ∧ d.x (univ D.B Λ S γ) = 1 ∧
      ∀ x ∉ 𝔫, IsUnit (d.x x) := by
  have : (S.edge D.B).D ≤ (Torus.lift a).ker := iSup₂_le fun w h => Subgroup.map_le_iff_le_comap.2 (unr w h)
  obtain ⟨H, _, _, _, _, d, ea, onto, ker⟩ := exists_dat 𝔫 le (Torus.lift a) 1 (fun _ h => this h) fun _ _ => rfl
  have k (g) (h : (univ D.B Λ S g).1 - 1 ∈ 𝔫) : d.π (toTorus _ _ g) = 1 := (ker _).2 ⟨(mem_fix 𝔫).2 h, rfl⟩
  simp only [← Torus.lift_toTorus, ← ea] at hφ hγ
  obtain ⟨C, _, _, _, _, x, v, flat, v_x, v_top, v_zero, e⟩ :=
    d.exists_disc (Λ := Λ) (n := 0) (Torus.lift b).toMonoidHom ⟨k _ hφ.1, hφ.2⟩ ⟨k _ hγ.1, hγ.2⟩ (one_pow _)
  exact ⟨powerSeriesOrderValuation (d.res Λ), { C, x, v, flat, v_x, v_top, v_zero }, d.ord_φ (k _ hφ.1) hφ.2.1, e.trans (map_one _), fun y h =>
    (v_zero _).1 ((v_x _).trans (order_eq_zero.2 fun k => h (d.const_le onto le (fun g e => (mem_fix 𝔫).1 ((ker g).1 e).1) k)))⟩

theorem exists_disc (t : Fix.Through D.toR θ.Θ) (hw : w ∉ D.pR) (hg : D.Good w) (hd : w.IsDeep D.K) (hφ : w.IsFrob D.K φ)
    (hv : v ∉ w.prime D.K ∪ D.pR) (hγ : v.IsFrob D.K γ) (hℓ : D.B.ell γ = 0) :
    ∃ S T : Lev D.K, Roomy S γ ∧ Roomy T γ ∧ w ∉ S.S ∧ T.S = S.S ∪ w.prime D.K ∧ ∃ (o : AddValuation (𝔸 D.B Λ S) ℕ∞)
      (d : Fix.Disc o φ), o (univ D.B Λ S φ - 1) = 1 ∧ d.x (univ D.B Λ S γ) = 1 ∧ IsUnit (d.x (θ.Θ S)) := by
  have pw := Place.isPrimeSet_prime D.K w
  have ps := pw.union (Place.isPrimeSet_prime D.K v)
  have st := D.isGoodModulus_basePlaces.stable
  obtain ⟨S, good, dj, 𝔫, _, le, one, ne⟩ := t _ ps (Set.disjoint_right.2 fun z h m =>
    h.elim (fun h => hw ((HartogsAlgebra.prime_iff st h).1 m)) fun h => hv (.inr ((HartogsAlgebra.prime_iff st h).1 m)))
  have mw : w ∈ w.prime D.K ∪ v.prime D.K := .inl (Place.mem_prime_self _ _)
  have mv : v ∈ w.prime D.K ∪ v.prime D.K := .inr (Place.mem_prime_self _ _)
  obtain ⟨Q, pQ, fine, room⟩ := HartogsAlgebra.exists_room 𝔫 le (S.level.union ps) Set.subset_union_left
    (good.R_subset.trans Set.subset_union_left) (.inr mv) hγ hℓ
  have gU := HartogsAlgebra.good_union good pQ fun z h => ⟨(fine z h).2.good, (fine z h).2.deep⟩
  have gT := HartogsAlgebra.good_union gU pw (by rintro _ ⟨g, h, rfl⟩; exact ⟨(D.good_smul (D.K_le_F h)).2 hg, hd.smul h⟩)
  have out {z} (h : z ∈ w.prime D.K ∪ v.prime D.K) : z ∉ S.S ∪ Q :=
    fun m => m.elim (Set.disjoint_right.1 dj h) fun m => (fine z m).1 (.inr h)
  obtain ⟨U, eU⟩ : ∃ U : Lev D.K, U.S = S.S ∪ Q := ⟨⟨_, gU.toIsLevel⟩, rfl⟩
  have sub : S.S ⊆ U.S := eU ▸ Set.subset_union_left
  obtain ⟨sp, rU⟩ := room U (eU ▸ Set.subset_union_right)
  rw [eU] at rU
  refine ⟨U, ⟨_, gT.toIsLevel⟩, rU gU (fun _ => Or.imp_left .inl) (out mv), (room ⟨_, gT.toIsLevel⟩ fun _ h => .inl (.inr h)).2 gT
    (Set.union_subset (fun _ => Or.imp_left .inl) fun _ h => .inl (.inr (.inl h))) (fun h => hv (.inl (h.resolve_left (out mv)))),
    eU ▸ out mw, by rw [eU], ?_⟩
  obtain ⟨a, oa, a1, -⟩ := sp.frob w (.inr mw) _ hφ
  obtain ⟨b, ob, b1, -⟩ := sp.frob v (.inr mv) _ hγ
  have a0 := oa v (.inr mv) (fun h => hv (.inl h)) _ hγ.mem_D
  have b0 := ob w (.inr mw) (fun h => hv (.inl (Place.prime_eq_of_mem h ▸ Place.mem_prime_self _ _))) _ hφ.mem_D
  rw [Fix.Slope.cl_eq] at a0 a1 b0 b1
  have k {g} (h : (univ D.B Λ S g).1 - 1 ∈ 𝔫) : (univ D.B Λ U g).1 - 1 ∈ 𝔫.comap (lower D.B sub) := by
    rwa [Ideal.mem_comap, RingHom.map_sub, RingHom.map_one, Fix.Slope.lower_univ]
  obtain ⟨o, d, h1, h2, h3⟩ := disc_of_chars (𝔫.comap (lower D.B sub)) (Ideal.map_le_iff_le_comap.2 fun y h => le (by
      rw [Fix.lower, Fix.push, Edge.map_algebraMap]
      exact Ideal.mem_map_of_mem _ ((Fix.isHom D.B le_rfl sub).I_le (.id Λ) h))) a b
    (fun z h g m => Fix.Slope.cl_eq (S := U.S) g ▸ oa z (.inl (S.level.pPlaces_subset h))
      (fun k => hw ((HartogsAlgebra.prime_iff st k).1 (.inl h))) g (Place.I_le_D _ m))
    ⟨k (one w mw φ hφ.mem_D), a1, b0⟩ ⟨k (one v mv γ hγ.mem_D), a0, b1⟩
  have u (y) := IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔫) 𝔫 y
  exact ⟨o, d, h1, h2, h3 _ ((u _).1 (isUnit_of_dvd_unit (Fix.Slope.lower_dvd θ.normRel good pQ
    (Set.disjoint_left.2 fun z h m => (fine z h).1 (.inl m)) (fun z h g f P e => (u _).2 ((fine z h).2.eul g f P e))
    U sub eU (eU ▸ gU)) ((u _).2 ne)))⟩

theorem dvd_of_disc [IsDomain Λ] {o : AddValuation (𝔸 D.B Λ S) ℕ∞} (d : Fix.Disc o φ) (h1 : o (univ D.B Λ S φ - 1) = 1) {P H : Λ[X]}
    (hP : P.coeff 0 = 1) (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (f : d.C →+* R), (∀ a ≠ 0, IsUnit (f (algebraMap Λ _ a))) →
      f (d.x (at' D.B S φ P)) ∣ f (d.x (at' D.B S φ H))) : ∃ u : Λ[X], P ∣ H * u ∧ IsUnit (u.eval 1) := by
  have n : d.v (d.x (at' D.B S φ P)) ≠ ⊤ := (d.v_x _).trans_ne (d.ord_poly_ne_top fun e => by simpa [hP] using congrArg (coeff · 0) e)
  obtain ⟨z, hz⟩ := FlatColon.mem_of_fibre d.ne_top (d.cancel n) ⊥ (θ := d.x (at' D.B S φ H)) fun q _ e => by
    rw [Ideal.map_bot, bot_sup_eq]
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q) _ _).1 ?_
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact h _ _ fun a n => (IsLocalization.AtPrime.isUnit_to_map_iff _ q _).2 fun m => n (e.le m)
  rw [Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at hz
  let _ := (d.x.comp (at' D.B S φ)).toRingHom.toAlgebra
  have : Module.Flat Λ[X] d.C := d.flat
  by_contra! k
  refine Ideal.map_comap_le (FlatColon.mem (I := .span {P}) (J := (maximalIdeal d.C).comap (algebraMap Λ[X] d.C)) (a := H) (y := (1 : d.C))
    (fun u m => (d.mem_iff h1 u).2 (k u (Ideal.mem_span_singleton.1 m))) ?_) isUnit_one
  rw [Ideal.map_span, Set.image_singleton, mul_one]
  exact Ideal.mem_span_singleton'.2 ⟨z, hz.symm⟩

end ArtinSoluble.L.Rep.DeepPrimes
