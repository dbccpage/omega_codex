import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.Cutoff
set_option autoImplicit false
open NumberField Matrix Topology Function
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.EquivariantPartitionOfUnity
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def sRel (b b' : FiniteAdelicGeneralLinear₂ K N) : Prop := ∃ γ : GL (Fin N) K, ∃ u ∈ X.U, b' = iK K N γ * b * u

def sSet : Setoid (FiniteAdelicGeneralLinear₂ K N) where
  r := sRel X
  iseqv := by
    refine ⟨fun b => ⟨1, 1, X.U.one_mem, by simp⟩, ?_, ?_⟩
    · rintro b b' ⟨γ, u, hu, rfl⟩
      refine ⟨γ⁻¹, u⁻¹, X.U.inv_mem hu, ?_⟩
      rw [map_inv]; group
    · rintro b b' b'' ⟨γ, u, hu, rfl⟩ ⟨γ', u', hu', rfl⟩
      refine ⟨γ' * γ, u * u', X.U.mul_mem hu hu', ?_⟩
      rw [map_mul]; group

def rep (a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N := (Quotient.mk (sSet X) a).out

theorem rep_spec (a : FiniteAdelicGeneralLinear₂ K N) : ∃ γ : GL (Fin N) K, ∃ u ∈ X.U, a = iK K N γ * rep X a * u :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (sSet X) a))

theorem rep_eq {a a' : FiniteAdelicGeneralLinear₂ K N} (h : sRel X a a') : rep X a' = rep X a := by
  unfold rep; rw [Quotient.sound (s := sSet X) h]

theorem act_inv_act (g : GL (Fin N) K) (x : X.H) : X.act g⁻¹ (X.act g x) = x := by
  rw [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, inv_mul_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one]

section pu
variable (P : FiniteAdelicGeneralLinear₂ K N → X.H → ℝ)

def Phi (b : FiniteAdelicGeneralLinear₂ K N) (g : GL (Fin N) K) (x : X.H) : ℝ := if g ∈ Gam X b then P b (rho X (X.act g⁻¹ x)) else 0

theorem Phi_inv {b : FiniteAdelicGeneralLinear₂ K N} {δ : GL (Fin N) K} (hδ : δ ∈ Gam X b) (g : GL (Fin N) K) (x : X.H) :
    Phi X P b (δ * g) (X.act δ x) = Phi X P b g x := by
  simp only [Phi, mul_mem_iff X hδ, _root_.mul_inv_rev, ArtinGaloisProofs.StabilizerFiniteness.act_mul, act_inv_act]

def phi (g : GL (Fin N) K) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : ℝ :=
  Phi X P (rep X a) ((rep_spec X a).choose⁻¹ * g) (X.act (rep_spec X a).choose⁻¹ x)

theorem phi_trans {a a' : FiniteAdelicGeneralLinear₂ K N} {γ : GL (Fin N) K} {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (h : a' = iK K N γ * a * u)
    (g : GL (Fin N) K) (x : X.H) : phi X P (γ * g) (X.act γ x) a' = phi X P g x a := by
  have hr : rep X a' = rep X a := rep_eq X ⟨γ, u, hu, h⟩
  obtain ⟨u1, hu1, h1⟩ := (rep_spec X a).choose_spec
  obtain ⟨u2, hu2, h2⟩ := (rep_spec X a').choose_spec
  set γ1 := (rep_spec X a).choose
  set γ2 := (rep_spec X a').choose
  set b := rep X a
  rw [hr] at h2
  have hδ : γ2⁻¹ * γ * γ1 ∈ Gam X b := by
    have key : iK K N γ * iK K N γ1 * b = iK K N γ2 * b * (u2 * u⁻¹ * u1⁻¹) := by
      have e : iK K N γ2 * b * u2 = iK K N γ * (iK K N γ1 * b * u1) * u := by rw [← h2, ← h1, h]
      calc iK K N γ * iK K N γ1 * b = (iK K N γ * (iK K N γ1 * b * u1) * u) * u⁻¹ * u1⁻¹ := by group
        _ = (iK K N γ2 * b * u2) * u⁻¹ * u1⁻¹ := by rw [e]
        _ = iK K N γ2 * b * (u2 * u⁻¹ * u1⁻¹) := by group
    have e2 : b⁻¹ * iK K N (γ2⁻¹ * γ * γ1) * b = u2 * u⁻¹ * u1⁻¹ := by
      calc b⁻¹ * iK K N (γ2⁻¹ * γ * γ1) * b = b⁻¹ * (iK K N γ2)⁻¹ * (iK K N γ * iK K N γ1 * b) := by
            rw [map_mul, map_mul, map_inv]; group
        _ = u2 * u⁻¹ * u1⁻¹ := by rw [key]; group
    show _ ∈ X.U
    rw [e2]
    exact X.U.mul_mem (X.U.mul_mem hu2 (X.U.inv_mem hu)) (X.U.inv_mem hu1)
  show Phi X P (rep X a') (γ2⁻¹ * (γ * g)) (X.act γ2⁻¹ (X.act γ x)) = Phi X P b (γ1⁻¹ * g) (X.act γ1⁻¹ x)
  rw [hr, ← Phi_inv X P hδ (γ1⁻¹ * g) (X.act γ1⁻¹ x)]
  congr 1
  · group
  · rw [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, ← ArtinGaloisProofs.StabilizerFiniteness.act_mul]; congr 1; group

theorem partitionOfUnity_of_cutoff (hP : ∀ b, ContDiffOn ℝ ∞ (P b) X.cone ∧
      (∀ z ∈ X.cone, ∃ W ∈ 𝓝 z, {g | g ∈ Gam X b ∧ ∃ y ∈ W, P b (X.act g⁻¹ y) ≠ 0}.Finite) ∧
      (∀ z ∈ X.cone, ∑ᶠ g, (if g ∈ Gam X b then P b (X.act g⁻¹ z) else 0) = 1)) :
    ArtinGalois.WhitneyFormsOnLists.EquivariantPartitionOfUnity₂ X (phi X P) where
  smooth g a := by
    show ContDiffOn ℝ ∞ (fun x => Phi X P (rep X a) ((rep_spec X a).choose⁻¹ * g)
      (X.act (rep_spec X a).choose⁻¹ x)) X.cone
    simp only [Phi]
    split_ifs
    · refine (hP (rep X a)).1.comp ((contDiffOn_radialRetraction X).comp ((act_contDiff X _).comp (act_contDiff X _)).contDiffOn ?_) ?_
      · intro x hx; exact ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hx)
      · intro x hx; exact rho_cone X (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hx))
    · exact contDiffOn_const
  eqv γ g x _ a := phi_trans X P X.U.one_mem (mul_one _).symm g x
  lev u hu g x a := by
    have := phi_trans X P (γ := 1) (a := a) (a' := a * u) hu (by rw [map_one, one_mul]) g x
    simpa [ArtinGaloisProofs.StabilizerFiniteness.act_one] using this
  scale r hr g x hx a := by
    show Phi X P (rep X a) ((rep_spec X a).choose⁻¹ * g) (X.act (rep_spec X a).choose⁻¹ (r • x)) =
      Phi X P (rep X a) ((rep_spec X a).choose⁻¹ * g) (X.act (rep_spec X a).choose⁻¹ x)
    simp only [Phi, act_smul]
    rw [rho_smul X hr (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hx))]
  locfin x hx a := by
    set γ1 := (rep_spec X a).choose
    set b := rep X a
    have hx1 : X.act γ1⁻¹ x ∈ X.cone := ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hx
    obtain ⟨W, hW, hfin⟩ := (hP b).2.1 (rho X (X.act γ1⁻¹ x)) (rho_cone X hx1)
    have hc : ContinuousAt (fun y => rho X (X.act γ1⁻¹ y)) x :=
      (rho_cont X hx1).comp (ArtinGaloisProofs.StabilizerFiniteness.act_cont X _).continuousAt
    refine ⟨_, hc.preimage_mem_nhds hW, (hfin.image (fun g' => γ1 * g')).subset ?_⟩
    rintro g ⟨y, hy, hne⟩
    have hne' : Phi X P b (γ1⁻¹ * g) (X.act γ1⁻¹ y) ≠ 0 := hne
    simp only [Phi] at hne'
    split_ifs at hne' with hg
    · refine ⟨γ1⁻¹ * g, ⟨hg, rho X (X.act γ1⁻¹ y), hy, ?_⟩, by group⟩
      rwa [rho_act X (inv_mem X hg)] at hne'
    · exact absurd rfl hne'
  sum x hx a := by
    set γ1 := (rep_spec X a).choose
    set b := rep X a
    have hx1 : X.act γ1⁻¹ x ∈ X.cone := ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hx
    show ∑ᶠ g, Phi X P b (γ1⁻¹ * g) (X.act γ1⁻¹ x) = 1
    have e := finsum_comp_equiv (Equiv.mulLeft γ1⁻¹) (f := fun g => Phi X P b g (X.act γ1⁻¹ x))
    simp only [Equiv.coe_mulLeft] at e
    rw [e, ← (hP b).2.2 _ (rho_cone X hx1)]
    refine finsum_congr fun g => ?_
    simp only [Phi]
    split_ifs with hg
    · rw [rho_act X (inv_mem X hg)]
    · rfl

end pu
end ArtinGaloisProofs.EquivariantPartitionOfUnity

theorem ArtinGalois.WhitneyFormsOnLists.equivariantPartitionOfUnityExists_holds : ArtinGalois.WhitneyFormsOnLists.EquivariantPartitionOfUnityExists := by
  unfold ArtinGalois.WhitneyFormsOnLists.EquivariantPartitionOfUnityExists
  intro K _ _ N X _
  choose P hP using fun b => ArtinGaloisProofs.EquivariantPartitionOfUnity.cutoff X b
  exact ⟨_, ArtinGaloisProofs.EquivariantPartitionOfUnity.partitionOfUnity_of_cutoff X P hP⟩
