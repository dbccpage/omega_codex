import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.CuspFormPairings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Par

section self
variable {K : Type} [Field K] [NumberField K]

theorem fd_self {F : Type} [Field F] [NumberField F] [Algebra F K] (h : Module.finrank F K = 1) (w : RamanujanSelberg.Pl K) :
    w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have hs := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) (w.under (𝓞 F))
  have hw : w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) (w.under (𝓞 F))).toFinset := Set.Finite.mem_toFinset _ |>.2 rfl
  have h1 := Finset.single_le_sum (f := fun x : RamanujanSelberg.Pl K => x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x)
    (fun _ _ => Nat.zero_le _) hw
  rw [hs, h] at h1
  have he := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have hf := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
  have : ArtinGaloisProofs.e_adj.fd F w ≤ 1 := (Nat.le_mul_of_pos_left _ he).trans h1
  show ArtinGaloisProofs.e_adj.fd F w = 1
  omega

theorem res_self [inst : Algebra K K] (hid : ∀ x : K, algebraMap K K x = x) (a : Dat K) : res K a = a := by
  obtain rfl : inst = Algebra.id K := Algebra.algebra_ext _ _ hid
  funext w m
  have hw : w.under (𝓞 K) = w := by ext x; rfl
  unfold res
  exact congrArg₂ a hw ((congrArg (· * m) (fd_self (F := K) (Module.finrank_self K) w)).trans (one_mul m))

theorem ind_self [inst : Algebra K K] (hid : ∀ x : K, algebraMap K K x = x) (a : Dat K)
    (v : RamanujanSelberg.Pl K) (m : ℕ) : ind K a v m = a v m := by
  obtain rfl : inst = Algebra.id K := Algebra.algebra_ext _ _ hid
  have hu : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 K) = w := fun w => by ext x; rfl
  have h1 : ∀ w : RamanujanSelberg.Pl K, ArtinGaloisProofs.e_adj.fd K w = 1 := fd_self (Module.finrank_self K)
  rw [ArtinGaloisProofs.e_adj.ind_eq]
  have : ArtinGaloisProofs.e_adj.placesOverDegreeDvd K v m = {v} := by
    ext w
    simp only [ArtinGaloisProofs.e_adj.placesOverDegreeDvd, Finset.mem_filter, Finset.mem_singleton, h1, one_dvd, and_true,
      Set.Finite.mem_toFinset]
    exact ⟨fun h => (hu w).symm.trans h, fun h => (hu w).trans h⟩
  rw [this, Finset.sum_singleton, h1]
  simp

end self

variable {M : Type} [Field M] [NumberField M]

def cj {F : Type} [Field F] [Algebra F M] (t : M ≃ₐ[F] M) (w : RamanujanSelberg.Pl M) : RamanujanSelberg.Pl M :=
  ⟨t • w.asIdeal, inferInstance, fun h => w.ne_bot (by rw [← inv_smul_smul t w.asIdeal, h, Ideal.smul_bot])⟩

def conjugateDatum {F : Type} [Field F] [Algebra F M] (t : M ≃ₐ[F] M) (a : Dat M) : Dat M := fun w m => a (cj t w) m

variable {F : Type} [Field F] [Algebra F M] {t : M ≃ₐ[F] M}

theorem conjPlace_injective₆ : Function.Injective (cj t) := fun w w' h =>
  HeightOneSpectrum.ext (MulAction.injective t (congrArg HeightOneSpectrum.asIdeal h))

theorem eventually_cofinite_conjugate_place {p : RamanujanSelberg.Pl M → Prop} (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ w in cofinite, p (cj t w) :=
  conjPlace_injective₆.tendsto_cofinite.eventually h

theorem conjugate_datum_ae_eq {a b : Dat M} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (conjugateDatum t a) (conjugateDatum t b) := eventually_cofinite_conjugate_place (t := t) h

theorem conjPlace_conjPlace_inv (w : RamanujanSelberg.Pl M) : cj t (cj t⁻¹ w) = w := HeightOneSpectrum.ext (smul_inv_smul t w.asIdeal)

theorem conjTw_of {b c : Dat M} (h : EqAtAlmostAllPlaces (conjugateDatum t b) c) : ConjTw t b c := by
  filter_upwards [h] with w hw w' hw' m hm
  rw [show w' = cj t w from HeightOneSpectrum.ext hw']
  exact hw m hm

theorem conjugate_datum_ae_eq_of_conjTw {b c : Dat M} (h : ConjTw t b c) : EqAtAlmostAllPlaces (conjugateDatum t b) c := by
  filter_upwards [h] with w hw m hm
  exact hw (cj t w) rfl m hm

theorem finrank_of_surj {A B : Type} [Field A] [Field B] [Algebra A B] (h : Function.Surjective (algebraMap A B)) :
    Module.finrank A B = 1 :=
  finrank_eq_one (1 : B) one_ne_zero fun w => (h w).imp fun c hc => by rw [Algebra.smul_def, mul_one, hc]

theorem res_one {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (h : Module.finrank A B = 1) (a : Dat A) (w : RamanujanSelberg.Pl B) (m : ℕ) : res B a w m = a (w.under (𝓞 A)) m := by
  unfold res
  rw [fd_self h, one_mul]

theorem mem_under {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (w : RamanujanSelberg.Pl B) (x : 𝓞 A) (y : 𝓞 B) (h : (y : B) = algebraMap A B x) :
    x ∈ (w.under (𝓞 A)).asIdeal ↔ y ∈ w.asIdeal := by
  rw [show y = algebraMap (𝓞 A) (𝓞 B) x from RingOfIntegers.ext h]
  rfl

theorem conj_form (hone : One) (hd : WeakTransferIffDataEq) (t : M ≃ₐ[ℚ] M) (f : RamanujanSelberg.Form M) (hf : Sph f.φ) :
    ∃ g : RamanujanSelberg.Form M, Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (conjugateDatum t (cuspFormDatum f)) := by
  let alg : Algebra M M := (t⁻¹ : M ≃ₐ[ℚ] M).toRingEquiv.toRingHom.toAlgebra
  have hsur : Function.Surjective (algebraMap M M) := (t⁻¹ : M ≃ₐ[ℚ] M).surjective
  have hfr : @Module.finrank M M _ _ alg.toModule = 1 := @finrank_of_surj M M _ _ alg hsur
  obtain ⟨g, hg⟩ := @hone M M _ _ _ _ alg hfr f hf
  obtain ⟨hd1, hd2, hd3, hd4⟩ := @hd M M _ _ _ _ alg
  have hS := hd4 f (single g) hg.1
  have hh : EqAtAlmostAllPlaces (isobaricSumDatum (single g)) (@res M M _ _ _ _ alg (cuspFormDatum f)) := (hd2 f (single g) hf hS).1 hg.1
  refine ⟨g, hS.2 (0 : Fin 1), ?_⟩
  filter_upwards [hh] with w hw m hm
  have e : isobaricSumDatum (single g) w m = cuspFormDatum g w m := by
    show ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [single]
  have h' := hw m hm
  rw [e] at h'
  rw [h', @res_one M M _ _ _ _ alg hfr]
  refine congrArg (fun u => cuspFormDatum f u m) (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))
  show _ ↔ x ∈ t • w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact @mem_under M M _ _ _ _ alg w x (t⁻¹ • x) rfl

end ArtinGaloisProofs.BaseChangeFibres
