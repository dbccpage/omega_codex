import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.SphericalHeckeSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSphericalVector
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

theorem irr_ne {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : ∃ a : σ.V, a ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  have hs : Subsingleton σ.V := ⟨fun a b => by rw [h a, h b]⟩
  have := σ.irr
  have e : (⊥ : Subrepresentation σ.π).toSubmodule = (⊤ : Subrepresentation σ.π).toSubmodule :=
    Submodule.eq_bot_of_subsingleton.trans Submodule.eq_bot_of_subsingleton.symm
  exact bot_ne_top (Subrepresentation.toSubmodule_injective e)

theorem E_fst {N : ℕ} (E : (Σ _ : Fin N, Fin 1) ≃ Fin N) (hE : Monotone fun a => (E.symm a).1) (a : Fin N) :
    (E.symm a).1 = a := by
  have inj : Function.Injective fun a => (E.symm a).1 := fun a b h => E.symm.injective
    (Sigma.ext h (heq_of_eq (Subsingleton.elim _ _)))
  exact (hE.strictMono_of_injective inj).apply_eq

theorem E_mk {N : ℕ} (E : (Σ _ : Fin N, Fin 1) ≃ Fin N) (hE : Monotone fun a => (E.symm a).1) (i : Fin N)
    (b : Fin 1) : E ⟨i, b⟩ = i := by
  have := E_fst E hE (E ⟨i, b⟩)
  rw [E.symm_apply_apply] at this
  exact this.symm

theorem map_tprod_cc {x : LocalCorrespondence.LF} {N : ℕ} (χ : Fin N → LocalCorrespondence.Irr x 1) (c : Fin N → (x.Kˣ →* ℂˣ))
    (hc : ∀ i, (χ i).IsCentralCharacter (c i)) (l : Fin N → x.G 1) (a : ∀ i, (χ i).V) :
    PiTensorProduct.map (fun i => (χ i).π (l i)) (PiTensorProduct.tprod ℂ a) =
      (∏ i, ((c i (GeneralLinearGroup.det (l i)) : ℂˣ) : ℂ)) • PiTensorProduct.tprod ℂ a := by
  have hl : ∀ i, l i = RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det (l i)) := fun i =>
    GeneralLinearGroup.ext fun a b => by
      fin_cases a; fin_cases b
      simp [RamanujanSelberg.blockScalarDiagonal]
  rw [PiTensorProduct.map_tprod, ← MultilinearMap.map_smul_univ]
  congr 1; funext i
  conv_lhs => rw [hl i]
  exact hc i _ _

theorem tprod_ne {N : ℕ} {V : Fin N → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (a : ∀ i, V i)
    (ha : ∀ i, a i ≠ 0) : PiTensorProduct.tprod ℂ a ≠ 0 := by
  choose f hf using fun i => Module.Projective.exists_dual_eq_one ℂ (ha i)
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin N) ℂ).compLinearMap f)) h
  simp [PiTensorProduct.lift.tprod, hf] at this

theorem open_fix {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : G → V) (K : Subgroup G)
    (hK : IsOpen (K : Set G)) (h : ∀ g, ∀ k ∈ K, f (g * k) = f g) : IsOpen {k | ∀ g, f (g * k) = f g} := by
  let H : Subgroup G :=
    { carrier := {k | ∀ g, f (g * k) = f g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by rw [← ha (g * a⁻¹), inv_mul_cancel_right] }
  exact Subgroup.isOpen_mono (H₁ := K) (H₂ := H) (fun k hk g => h g k hk) hK

theorem expo {N : ℕ} (i : Fin N) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (1 : ℂ)) - ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), (1 : ℂ))
      = ((N - 1 - i.val : ℕ) : ℂ) - (i.val : ℂ) := by
  have h1 : (Finset.univ.filter fun j : Fin N => i < j) = Finset.Ioi i := by ext; simp
  have h2 : (Finset.univ.filter fun j : Fin N => j < i) = Finset.Iio i := by ext; simp
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Fin.card_Ioi, Fin.card_Iio]
  simp

variable {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k)

theorem scal {e : Fin N → ℂ} (c : Fin N → ((w.adicCompletion k)ˣ →* ℂˣ))
    (hc : ∀ i, ArtinGalois.AutomorphicHeckeAnalysis.URep2.IsUnramifiedCharWithValue w (c i) (e i))
    {p : GL (Fin N) (w.adicCompletion k)} (hp : Up (v := w) p) (t : Fin N → (w.adicCompletion k)ˣ)
    (ht : ∀ i, (t i : w.adicCompletion k) = p.val i i) :
    iwasawaSphericalFunction (v := w) e p = (∏ i : Fin N, ((‖(t i : w.adicCompletion k)‖ : ℝ) : ℂ) ^
      ((((N - 1 - i.val : ℕ) : ℂ) - (i.val : ℂ)) / 2)) * ∏ i, ((c i (t i) : ℂˣ) : ℂ) := by
  obtain ⟨u, μ, s, hu, hs, rfl, hd⟩ := hp.dec
  rw [(isPhi_iwasawaSphericalFunction e) u μ _ hs hu]
  have hs1 : ∀ i, ‖((s i : (w.adicCompletion k)ˣ) : w.adicCompletion k)‖ = 1 := diagonal_mem_integralGL_iff.1 hs
  have ht' : ∀ i, t i = unif w ^ μ i * s i := fun i => Units.ext (by rw [ht i, hd i, Units.val_mul])
  have hn : ∀ i, ‖(t i : w.adicCompletion k)‖ = qv w ^ (-μ i) := fun i => by
    rw [ht', Units.val_mul, norm_mul, norm_unif_zpow, hs1, mul_one]
  have hct : ∀ i, ((c i (t i) : ℂˣ) : ℂ) = e i ^ μ i := fun i => by
    rw [ht', map_mul, map_zpow, (hc i).1 _ (hs1 i), mul_one, Units.val_zpow_eq_zpow_val,
      (hc i).2 _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif]
  simp only [hct, hn]
  congr 1
  rw [δnh, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hq : (0 : ℝ) ≤ qv w := (residueCard_pos₃ w).le
  have hi := i.2
  rw [← Real.rpow_intCast, show ((((N - 1 - i.val : ℕ) : ℂ) - (i.val : ℂ)) / 2) =
      (((((N - 1 - i.val : ℕ) : ℝ) - (i.val : ℝ)) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (Real.rpow_nonneg hq _), ← Real.rpow_mul hq,
    Nat.cast_sub (by omega : i.val ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
  congr 2
  push_cast; ring

end ArtinGaloisProofs.UnramifiedSphericalVector
