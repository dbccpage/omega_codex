import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem padicHodge_properties : LocalLiftingRing.LiftingRingHypotheses PadicHodge.D := BreuilKisin.deformationRing_hypotheses_holds

theorem good {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) : Good p (loc k P) := padicHodge_properties.good t.1 t.2.1

theorem red_cj_eq_one {X : GL (Fin n) (Ol p)} {σ : Rep n (Ol p)} {g : G} (h : red σ g = 1) :
    red (cj X σ) g = 1 := by
  rw [LocalLiftingRing.red_conjRep₂]; simp [LocalLiftingRing.cj, h]

theorem red_eq_one_of_red_cj_eq_one {X : GL (Fin n) (Ol p)} {σ : Rep n (Ol p)} {g : G} (h : red (cj X σ) g = 1) :
    red σ g = 1 := by
  have := red_cj_eq_one (X := X⁻¹) h
  rwa [conjRep_conjRep₂, inv_mul_cancel, conjRep_one₂] at this

theorem conn_of_connect {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ρ₁ ρ₂ : Rep n (Ol p)}
    (c : ArtinGalois.Loc.Connect k P ρ₁ ρ₂) :
    (∀ g ∈ loc k P, red ρ₁ g = 1 ∧ red ρ₂ g = 1) ∧ ∃ h, Conn (loc k P) (PadicHodge.D.S k k P h) ρ₁ ρ₂ := by
  obtain ⟨r, h, E, R, ρ, I, cr, -, -, o⟩ := c
  exact ⟨r, h, ((LocalLiftingRing.bridge padicHodge_properties.a p n E _ ρ₁ ρ₂ R ρ cr.fd (good t)
    (cr.univ.congr fun g hg => (r g hg).1.symm)).2.2 _ I cr.quot).1 o⟩

theorem over_one {k : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ k) (E : Cf p) :
    Over E (loc k P) (fun _ => (1 : GL (Fin n) (kl p))) := by
  refine ⟨fun _ _ _ _ => by simp, ⟨k, fd, fun _ _ _ => rfl⟩, fun g _ i j => ?_⟩
  by_cases e : i = j
  · exact ⟨1, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩

theorem connect_of_conn {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ρ₁ ρ₂ : Rep n (Ol p)}
    (r : ∀ g ∈ loc k P, red ρ₁ g = 1 ∧ red ρ₂ g = 1) {h : HodgeTateWeightFamily p}
    (c : Conn (loc k P) (PadicHodge.D.S k k P h) ρ₁ ρ₂) : ArtinGalois.Loc.Connect k P ρ₁ ρ₂ := by
  obtain ⟨E, fE, lE⟩ := padicHodge_properties.lg p k P t.1
  obtain ⟨R, ρ, u⟩ := padicHodge_properties.a.univEx p n E _ _ fE (good t) (over_one t.1 E)
  obtain ⟨I, q, -, -⟩ := padicHodge_properties.K n p k P E _ R ρ h t.1 t.2.1 t.2.2 fE lE u k le_rfl t.1
  exact ⟨r, h, E, R, ρ, I, ⟨fE, lE, u, q⟩, c.S₁, c.S₂, ((LocalLiftingRing.bridge padicHodge_properties.a p n E _ ρ₁ ρ₂ R ρ fE (good t)
    (u.congr fun g hg => (r g hg).1.symm)).2.2 _ I q).2 c⟩

theorem S_res' {k k' k'' : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) (t' : ArtinGalois.Loc.IsPadicPlace p k' P)
    (le : k ≤ k'') (f'' : FiniteDimensional ℚ k'') (h1 : loc k' P ≤ loc k'' P) {h : HodgeTateWeightFamily p}
    {σ σ' : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (r : IsRep (loc k P) σ) (s : PadicHodge.D.S k k'' P h σ)
    (e : ∀ g ∈ loc k' P, σ' g = X * σ g * X⁻¹) : PadicHodge.D.S k' k' P h σ' := by
  have h0 : loc k' P ≤ loc k P := h1.trans (loc_mono le)
  have r' : IsRep (loc k' P) σ' := TensorProductLifting.IsRep.congr (isRep_conjRep₂ (r.mono h0) X) e
  have i : Iso (loc k' P) (gen σ) (gen σ') := Iso.gen ⟨X, e⟩
  exact ⟨(padicHodge_properties.L.res n p k k' P σ σ' t t' h0 r r' i).2 h s.1,
    (padicHodge_properties.L.res n p k'' k' P σ σ' ⟨f'', t.2⟩ t' h1 (r.mono (loc_mono le)) r' i).1 s.2⟩

theorem move_conn {k k'' k' : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {h : HodgeTateWeightFamily p} (le : k ≤ k'')
    (f'' : FiniteDimensional ℚ k'') {ρ₁ ρ₂ : Rep n (Ol p)} {X₀ : GL (Fin n) (Ol p)}
    (c : Conn (loc k P) (PadicHodge.D.S k k'' P h) ρ₁ (cj X₀ ρ₂)) (fk : FiniteDimensional ℚ k')
    (hk : loc k' P ≤ loc k'' P) (hr : ∀ g ∈ loc k' P, red ρ₁ g = 1) (X X' : GL (Fin n) (Ol p)) :
    ArtinGalois.Loc.Connect k' P (cj X ρ₁) (cj X' ρ₂) := by
  have t' : ArtinGalois.Loc.IsPadicPlace p k' P := ⟨fk, t.2⟩
  have h0 : loc k' P ≤ loc k P := hk.trans (loc_mono le)
  have d := padicHodge_properties.move (good t) (good t') c X 1 (fun g hg => by simpa using h0 hg)
    (S' := PadicHodge.D.S k' k' P h) (fun σ σ' r s e => S_res' t t' le f'' hk r s (by simpa using e))
    (σ := cj X ρ₁) (σ' := cj (X * X₀) ρ₂) (fun g _ => by simp [LocalLiftingRing.cj])
    (fun g _ => by simp [LocalLiftingRing.cj, mul_assoc])
  have r₂ : ∀ g ∈ loc k' P, red ρ₂ g = 1 := fun g hg =>
    red_eq_one_of_red_cj_eq_one (X := X₀) ((c.red_eq g (h0 hg)).trans (hr g hg))
  have d' := Conn.choice padicHodge_properties.a (good t') (X' := X')
    (fun σ Y r s => padicHodge_properties.L.cj t' r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen le_rfl fk s) d
    (fun g hg => (red_cj_eq_one (r₂ g hg)).trans (red_cj_eq_one (hr g hg)).symm)
  exact connect_of_conn t' (fun g hg => ⟨red_cj_eq_one (hr g hg), red_cj_eq_one (r₂ g hg)⟩) d'

theorem connect_of_simB {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ρ₁ ρ₂ : Rep n (Ol p)}
    (s : simB PadicHodge.D n p k P ρ₁ ρ₂) : ∃ k₁, k ≤ k₁ ∧ FiniteDimensional ℚ k₁ ∧ ∀ k' : Fld,
      FiniteDimensional ℚ k' → loc k' P ≤ loc k₁ P → ∀ X X' : GL (Fin n) (Ol p),
        ArtinGalois.Loc.Connect k' P (cj X ρ₁) (cj X' ρ₂) := by
  obtain ⟨-, -, X₀, -, h2⟩ := (padicHodge_properties.si n p k P _ _).1 s
  obtain ⟨h, k'', le, f'', c⟩ := h2 t.2.2
  obtain ⟨E, -, -, o⟩ := padicHodge_properties.a.over_lift (good t) (σ := ρ₁) ⟨c.rep₁, fun _ _ => rfl⟩
  obtain ⟨N, fN, hN⟩ := o.2.1
  refine ⟨k'' ⊔ N, le.trans le_sup_left, fd_sup f'' fN, fun k' fk hk X X' =>
    move_conn t le f'' c fk (hk.trans (loc_mono le_sup_left)) (fun g hg => ?_) X X'⟩
  have hg' := hk hg
  exact hN g ((loc_mono (le.trans le_sup_left)) hg') (Gal_anti le_sup_right hg'.2)

theorem simB_of_connect {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ρ₁ ρ₂ : Rep n (Ol p)}
    (c : ArtinGalois.Loc.Connect k P ρ₁ ρ₂) : simB PadicHodge.D n p k P ρ₁ ρ₂ :=
  let ⟨_, _, d⟩ := conn_of_connect t c; padicHodge_properties.of_conn t le_rfl t.1 d

open ArtinGalois.Loc in
theorem approx_of_simB {k k₀ : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) (le : k ≤ k₀)
    (f₀ : FiniteDimensional ℚ k₀) {U U' : Rep n (Ql p)} {ρ ρ' : Rep n (Ol p)} (l₁ : Lat k₀ P U ρ)
    (l₂ : Lat k₀ P U' ρ') (s : simB PadicHodge.D n p k₀ P ρ ρ') : Approx k P U U' := by
  obtain ⟨k₁, le₁, f₁, H⟩ := connect_of_simB ⟨f₀, t.2⟩ s
  refine ⟨k₁, le.trans le₁, f₁, ρ, ρ', l₁.mono (loc_mono le₁), l₂.mono (loc_mono le₁), ?_⟩
  simpa [conjRep_one₂] using H k₁ f₁ le_rfl 1 1

open ArtinGalois.Loc in
theorem exists_simB_of_approx {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' : Rep n (Ql p)}
    (a : Approx k P U U') : ∃ k₀, k ≤ k₀ ∧ FiniteDimensional ℚ k₀ ∧ ∃ ρ ρ', Lat k₀ P U ρ ∧
      Lat k₀ P U' ρ' ∧ simB PadicHodge.D n p k₀ P ρ ρ' ∧ PadicHodge.D.cris n p k₀ P ρ ∧ PadicHodge.D.cris n p k₀ P ρ' := by
  obtain ⟨k₀, le, f₀, ρ, ρ', l₁, l₂, c⟩ := a
  have t₀ : ArtinGalois.Loc.IsPadicPlace p k₀ P := ⟨f₀, t.2⟩
  obtain ⟨-, h, d⟩ := conn_of_connect t₀ c
  exact ⟨k₀, le, f₀, ρ, ρ', l₁, l₂, simB_of_connect t₀ c, d.S₁.2, d.S₂.2⟩

open ArtinGalois.Loc in
theorem approx_symm {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U U' : Rep n (Ql p)}
    (a : Approx k P U U') : Approx k P U' U := by
  obtain ⟨k₀, le, f₀, ρ, ρ', l₁, l₂, s, -⟩ := exists_simB_of_approx t a
  exact approx_of_simB t le f₀ l₂ l₁ (padicHodge_properties.symm s)

open ArtinGalois.Loc in
theorem connect_res {k k' : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) (le : k ≤ k')
    (f' : FiniteDimensional ℚ k') {ρ ρ' : Rep n (Ol p)} (X X' : GL (Fin n) (Ol p))
    (c : Connect k P ρ ρ') : Connect k' P (cj X ρ) (cj X' ρ') := by
  obtain ⟨r, h, d⟩ := conn_of_connect t c
  rw [← conjRep_one₂ ρ'] at d
  exact move_conn t le_rfl t.1 d f' (loc_mono le) (fun g hg => (r g (loc_mono le hg)).1) X X'

end ArtinGaloisProofs.B3approx
