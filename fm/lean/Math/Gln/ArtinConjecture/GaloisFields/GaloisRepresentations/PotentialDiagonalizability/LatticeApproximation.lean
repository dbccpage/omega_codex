import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.PotentialDiagonalisability.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section

namespace ArtinGaloisProofs.PotentialDiagonalizability
open ArtinGalois.Loc
variable {p n : ℕ} [Fact p.Prime]

theorem lattice (k : Fld) (P : Ideal Zb) (U : Rep n (Ql p)) (hat : ArtinGalois.Loc.IsPadicPlace p k P) (hU : IsPotentiallyCrystallineAt k P U) :
    ∃ ρ : Rep n (Ol p), AutomorphyLiftingStatement.IsRep (loc k P) ρ ∧ AutomorphyLiftingStatement.Iso (loc k P) U (gen ρ) ∧ PadicHodge.D.IsPotentiallyCrystalline₂ k P ρ := by
  obtain ⟨fd, hm, hp⟩ := hat
  obtain ⟨⟨hh, hc⟩, k₁, l₁, f₁, cr⟩ := hU
  obtain ⟨j, h⟩ := LarsenPink.exists_ind hm hp
  have r0 : _root_.PadicHodge.IsRepL (_root_.PadicHodge.localGaloisComap j k P) (fun γ => U (_root_.PadicHodge.res j γ)) :=
    ⟨LarsenPink.isOpen_localGaloisSubgroup h k, fun a ha b hb => by simp only [map_mul]; exact hh _ ha _ hb,
      hc.comp (LarsenPink.res_cont j).continuousOn fun γ hγ => hγ⟩
  obtain ⟨X, hX⟩ := _root_.PadicHodge.exists_lat r0
  have r1 : _root_.PadicHodge.IsRepL (_root_.PadicHodge.localGaloisComap j k P) (fun γ => X * U (_root_.PadicHodge.res j γ) * X⁻¹) :=
    ⟨r0.1, fun a ha b hb => by simp only [r0.2.1 a ha b hb]; group, by
      simp only [Units.val_mul]; exact (continuousOn_const.mul r0.2.2).mul continuousOn_const⟩
  obtain ⟨ρ, hρ⟩ := _root_.PadicHodge.push_ex j r1 hX
  have e : ∀ g ∈ loc k P, gen ρ g = X * U g * X⁻¹ := _root_.PadicHodge.loc_all h fun γ hγ => hρ γ hγ
  have r : AutomorphyLiftingStatement.IsRep (loc k P) ρ :=
    _root_.PadicHodge.isRep_of h ⟨r1.1, fun a ha b hb => by
        rw [hρ _ (mul_mem ha hb), hρ _ ha, hρ _ hb]; exact r1.2.1 a ha b hb,
      r1.2.2.congr fun γ hγ => by simp only [hρ γ hγ]⟩
  refine ⟨ρ, r, ⟨X, e⟩, k₁, l₁, f₁, ⟨f₁, hm, hp, r.mono (loc_mono l₁)⟩, fun j' hj' => ?_⟩
  have := f₁
  refine (_root_.PadicHodge.local_properties_restrict_iso (_root_.PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hj' k₁) (ρ := fun γ => U (_root_.PadicHodge.res j' γ)) (X := X) le_rfl
    fun γ hγ => e _ (loc_mono l₁ hγ)).1 ?_
  exact cr j' hj'

theorem over_one (E : Cf p) (H : Subgroup G) : Over E H (fun _ => (1 : GL (Fin n) (kl p))) :=
  ⟨fun _ _ _ _ => (one_mul _).symm, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, fun g _ a b => by
    by_cases e : a = b
    · exact ⟨1, by simp [e]⟩
    · exact ⟨0, by simp [e]⟩⟩

theorem univ_congr {E : Cf p} {H : Subgroup G} {ρb ρb' : Rep n (kl p)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (e : ∀ g ∈ H, ρb g = ρb' g) (u : IsUniv E H ρb R ρ) : IsUniv E H ρb' R ρ :=
  ⟨⟨u.1.hom, u.1.cont, fun g hg i j => e g hg ▸ u.1.red g hg i j⟩, fun A σ s =>
    u.2 A σ ⟨s.hom, s.cont, fun g hg i j => (e g hg).symm ▸ s.red g hg i j⟩⟩

theorem connect (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (ρ₁ ρ₂ : Rep n (Ol p)) (t : LocalLiftingRing.At p k P)
    (t₁ : ∀ g ∈ loc k P, red ρ₁ g = 1) (t₂ : ∀ g ∈ loc k P, red ρ₂ g = 1)
    (c : Conn (loc k P) (PadicHodge.D.S k k P h) ρ₁ ρ₂) : Connect k P ρ₁ ρ₂ := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have hG := Kt.gl p k P Fact.out t.1 t.2.1
  obtain ⟨E, fE, lE⟩ := Kt.lg p k P t.1
  obtain ⟨R, ρ, u⟩ := Kt.a.univEx p n E (loc k P) _ fE hG (over_one E (loc k P))
  obtain ⟨I, q, -⟩ := Kt.K n p k P E _ R ρ h t.1 t.2.1 t.2.2 fE lE u k le_rfl t.1
  exact ⟨fun g hg => ⟨t₁ g hg, t₂ g hg⟩, h, E, R, ρ, I, ⟨fE, lE, u, q⟩, c.S₁, c.S₂,
    ((LocalLiftingRing.bridge Kt.a p n E _ ρ₁ ρ₂ R ρ fE hG (univ_congr (fun g hg => (t₁ g hg).symm) u)).2.2 _ I q).2 c⟩

theorem kill (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)) (fd : FiniteDimensional ℚ k) (hm : P.IsMaximal)
    (r : AutomorphyLiftingStatement.IsRep (loc k P) σ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc k P, g ∈ Gal N → red σ g = 1 := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨E, fE, -, o⟩ := Kt.a.over_lift (Kt.gl p k P Fact.out fd hm) (σ := σ) ⟨r, fun _ _ => rfl⟩
  exact o.2.1

theorem generic_diagonal (χ : Fin n → G → (Ol p)ˣ) :
    TensorProductLifting.dg (fun i g => Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (χ i g)) = gen (TensorProductLifting.dg χ) := by
  funext g
  refine Units.ext ?_
  ext a b
  by_cases e : a = b
  · simp [gen, TensorProductLifting.dg, e]
  · simp [gen, TensorProductLifting.dg, e]

theorem approx (k : Fld) (P : Ideal Zb) (hp : (p : Zb) ∈ P) (ρ τ : Rep n (Ol p)) (U : Rep n (Ql p))
    (i : AutomorphyLiftingStatement.Iso (loc k P) U (gen ρ)) (s : simB PadicHodge.D n p k P ρ τ) : Approx k P U (gen τ) := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨fd, hm, X, -, h2⟩ := (Kt.si n p k P ρ τ).1 s
  obtain ⟨h, k₂, l₂, f₂, c⟩ := h2 hp
  obtain ⟨N, fN, hN⟩ := kill k P ρ fd hm c.rep₁
  have f' : FiniteDimensional ℚ ((k₂ ⊔ N : Fld)) := fd_sup f₂ fN
  have le : k ≤ k₂ ⊔ N := l₂.trans le_sup_left
  have m : loc (k₂ ⊔ N) P ≤ loc k P := loc_mono le
  have hred : ∀ g ∈ loc (k₂ ⊔ N) P, red ρ g = 1 := fun g hg =>
    hN g (m hg) (Gal_anti le_sup_right hg.2)
  have c' : Conn (loc (k₂ ⊔ N) P) (PadicHodge.D.S (k₂ ⊔ N) (k₂ ⊔ N) P h) ρ (cj X τ) :=
    Kt.move (Kt.good fd hm) (Kt.good f' hm) c 1 1 (fun g hg => by simpa using m hg)
      (fun σ σ' r s e => Kt.S_res ⟨fd, hm, hp⟩ ⟨f', hm, hp⟩ m l₂ f' le_sup_left le_rfl f₂ r s
        (X := 1) (by simpa using e))
      (fun g _ => by simp) (fun g _ => by simp)
  exact ⟨k₂ ⊔ N, le, f', ρ, cj X τ, i.mono m, (iso_conjRep₂ X τ).gen,
    connect _ P h _ _ ⟨f', hm, hp⟩ hred (fun g hg => (c'.red_eq g hg).trans (hred g hg)) c'⟩

end ArtinGaloisProofs.PotentialDiagonalizability

namespace ArtinGalois.Loc
open ArtinGaloisProofs.PotentialDiagonalizability

theorem potentialDiagonalisability_holds : PotentialDiagonalisability₂ := by
  intro p n _ k P U hat hU
  obtain ⟨ρ, r, i, c⟩ := lattice k P U hat hU
  obtain ⟨k', le, fd, -, χ, rχ, cχ, s⟩ :=
    BreuilKisin.potentiallyDiagonalisable_of_potentiallyCrystalline n p k P ρ hat.1 hat.2.1 hat.2.2 r c
  refine ⟨k', le, fd, fun l g => Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (χ l g), ?_⟩
  rw [generic_diagonal χ]
  refine ⟨⟨fun a ha b hb => ?_, rχ.2⟩, fun j hj => cχ.2 j hj,
    approx k' P hat.2.2 ρ _ U (i.mono (loc_mono le)) s⟩
  simp only [gen, rχ.1 a ha b hb, map_mul]

end ArtinGalois.Loc
