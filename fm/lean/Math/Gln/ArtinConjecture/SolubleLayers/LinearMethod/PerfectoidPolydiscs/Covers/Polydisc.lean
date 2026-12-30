import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {N : ℕ} {J : Type} [Fintype J]
namespace PerfectoidCovers
open Disc
variable {ι κ μ X Y Z : Type} [Fintype ι] [Fintype κ] [Fintype μ] {D : Disc p ι X} {E : Disc p κ Y} {G : Disc p μ Z}
  {x : Pt p (Hol D)} {V : Set (Pt p (Hol D))} {ρ ρ' : ℝ}

theorem ball_le (h : ρ ≤ ρ') : ball D ρ ⊆ ball D ρ' := fun _ hx f B H => hx f B fun y hy => H y (hy.trans h)
theorem coord_le (h : x ∈ ball D ρ) (i) : x (Hol.coord D i 1) ≤ ρ := h _ _ fun y hy => by rw [ev_coord]; exact (Ser.norm_T_le y i).trans hy
theorem coord_lt_one (h : x ∈ spec D) (i) : x (Hol.coord D i 1) < 1 :=
  have ⟨_, hρ, h⟩ := Set.mem_iUnion₂.1 h
  (coord_le h i).trans_lt hρ.2
theorem eventually_ball (hV : V ⊆ spec D) (hc : IsCompact V) : ∀ᶠ ρ in 𝓝[<] 1, V ⊆ ball D ρ := by
  have : ∀ᶠ ρ : ℝ in 𝓝 1, ∀ x ∈ V, ∀ i, x (Hol.coord D i 1) < ρ := hc.eventually_forall_of_forall_eventually fun x hx =>
    eventually_all.2 fun i => (Pt.continuous_val _).snd'.continuousAt.eventually_lt continuousAt_fst (coord_lt_one (hV hx) i)
  filter_upwards [nhdsWithin_le_nhds this, Ioo_mem_nhdsLT one_pos] with ρ h hρ x hx using (mem_ball_iff D hρ).2 ⟨hV hx, fun i => (h x hx i).le⟩
theorem exists_rad {P : ℝ → Prop} (h : ∀ᶠ ρ in 𝓝[<] 1, P ρ) : ∃ ρ ∈ Set.Ioo 0 1, P ρ := (Eventually.and (Ioo_mem_nhdsLT one_pos) h).exists
theorem isCompact_of_bdd (hV : IsClosed V) (h : ∀ i, ∀ᶠ ρ in 𝓝[<] 1, ∀ x ∈ spec D ∩ V, x (Hol.coord D i 1) ≤ ρ) : IsCompact (spec D ∩ V) := by
  obtain ⟨ρ, hρ, h⟩ := exists_rad (eventually_all.2 h)
  rw [show spec D ∩ V = ball D ρ ∩ V from Set.ext fun x =>
    ⟨fun hx => ⟨(mem_ball_iff D hρ).2 ⟨hx.1, fun i => h i x hx⟩, hx.2⟩, fun hx => ⟨((mem_ball_iff D hρ).1 hx.1).1, hx.2⟩⟩]
  exact (isCompact_ball D hρ.2).inter_right hV
theorem isCompact_legs {C : J → Set (Pt p (Hol Λ.B1.D))} (hC : ∀ j, C j ⊆ spec _) (hc : ∀ j, IsCompact (C j)) :
    IsCompact {x ∈ spec (LegDisc Λ J) | ∀ j, x.comap (legAt Λ j) ∈ C j} :=
  isCompact_of_bdd (V := {x | ∀ j, x.comap (legAt Λ j) ∈ C j})
    (by rw [Set.setOf_forall]; exact isClosed_iInter fun j => (hc j).isClosed.preimage (Pt.continuous_comap _))
    fun j => (eventually_ball (hC j) (hc j)).mono fun ρ h x hx => by simpa using coord_le (h (hx.2 j)) 0
theorem isCompact_pair [Nonempty X] [Nonempty Y] {W} (hV : V ⊆ spec D) (cV : IsCompact V) (hW : W ⊆ spec E) (cW : IsCompact W) :
    IsCompact {z ∈ spec (D.prod E) | z.comap (Hol.pull _ D Prod.fst) ∈ V ∧ z.comap (Hol.pull _ E Prod.snd) ∈ W} := by
  refine isCompact_of_bdd ((cV.isClosed.preimage (Pt.continuous_comap _)).inter (cW.isClosed.preimage (Pt.continuous_comap _))) ?_
  rintro (i | i)
  · rw [← pull_coord isMor_fst (k := i) fun _ => rfl]; exact (eventually_ball hV cV).mono fun ρ h x hx => coord_le (h hx.2.1) i
  · rw [← pull_coord isMor_snd (k := i) fun _ => rfl]; exact (eventually_ball hW cW).mono fun ρ h x hx => coord_le (h hx.2.2) i

section
variable {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {φ φ' : Hol D →ₐ[ℂ_[p]] Ω}
variable (φ) in
def chr (i : ι) : AddChar (PInvertedNaturals p) Ω where
  toFun a := φ (Hol.coord D i a)
  map_zero_eq_one' := by rw [← map_one φ]; congr 1; ext; simp
  map_add_eq_mul' a b := by rw [← map_mul]; congr 1; ext; simp [AddChar.map_add_eq_mul]
theorem comp_mem {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {f : R →ₐ[ℂ_[p]] S} {Z Z'} (h : Set.MapsTo (Pt.comap f) Z' Z)
    {φ : S →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z') : .of (φ.comp f) ∈ Z := h m
theorem point_ext (h : .of φ ∈ spec D) (h' : .of φ' ∈ spec D) (e : ∀ i a, φ (Hol.coord D i a) = φ' (Hol.coord D i a)) : φ = φ' :=
  (existsUnique_point D (chr φ') (coord_lt_one h')).unique ⟨h, e⟩ ⟨h', fun _ _ => rfl⟩
theorem existsUnique_pair [Nonempty X] [Nonempty Y] {ψ : Hol E →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ spec D) (h' : .of ψ ∈ spec E) :
    ∃! χ : Hol (D.prod E) →ₐ[ℂ_[p]] Ω, .of χ ∈ spec _ ∧ χ.comp (Hol.pull _ D Prod.fst) = φ ∧ χ.comp (Hol.pull _ E Prod.snd) = ψ := by
  have l (i) := pull_coord (isMor_fst (D := D) (E := E)) (i := .inl i) (k := i) fun _ => rfl
  have r (i) := pull_coord (isMor_snd (D := D) (E := E)) (i := .inr i) (k := i) fun _ => rfl
  refine (existsUnique_congr fun χ => and_congr_right fun hχ => ?_).1
    (existsUnique_point (D.prod E) (Sum.elim (chr φ) (chr ψ)) (Sum.rec (coord_lt_one h) (coord_lt_one h')))
  simp only [Sum.forall, ← l, ← r]
  refine and_congr ⟨fun e => point_ext (comp_mem (Hol.mapsTo_pull isMor_fst) hχ) h e, ?_⟩ ⟨fun e => point_ext (comp_mem (Hol.mapsTo_pull isMor_snd) hχ) h' e, ?_⟩ <;>
    (rintro rfl _ _; rfl)

theorem chr_eq_zero {t : AddChar (PInvertedNaturals p) Ω} (h : t 1 = 0) (a) : t a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · simp [ha]
  obtain ⟨n, m, e⟩ := a.2
  have hm : m ≠ 0 := by rintro rfl; simp [ha, (Fact.out : p.Prime).ne_zero] at e
  refine eq_zero_of_pow_eq_zero (n := p ^ n) ?_
  rw [← t.map_nsmul_eq_pow, show p ^ n • a = m • (1 : PInvertedNaturals p) from Subtype.ext (by simpa [Ser.coe_nat, mul_comm] using e),
    t.map_nsmul_eq_pow, h, zero_pow hm]
theorem of_ev (o : X) : Pt.of ((Algebra.ofId _ Ω).comp (Hol.ev D o)) = cpt D o := Pt.ext fun s => norm_algebraMap' Ω (Hol.ev D o s)
theorem rad_eq_zero {o : X} : D.rad o = 0 ↔ ∀ i, D.T o i 1 = 0 := norm_eq_zero.trans funext_iff
theorem point_eq_origin {o : X} (ho : D.rad o = 0) (h : .of φ ∈ spec D) :
    φ = (Algebra.ofId _ Ω).comp (Hol.ev D o) ↔ ∀ i, φ (Hol.coord D i 1) = 0 := by
  have z (i) : (Algebra.ofId _ Ω).comp (Hol.ev D o) (Hol.coord D i 1) = 0 := by simp [rad_eq_zero.1 ho]
  exact ⟨fun e => e ▸ z, fun e => point_ext h (by rw [of_ev]; exact cpt_mem D o) fun i a =>
    (chr_eq_zero (t := chr φ i) (e i) a).trans (chr_eq_zero (t := chr ((Algebra.ofId _ Ω).comp (Hol.ev D o)) i) (z i) a).symm⟩
end

theorem eq_origin {o : X} (ho : D.rad o = 0) (h : x ∈ spec D) (e : ∀ i, x (Hol.coord D i 1) = 0) : x = cpt D o := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  rw [(point_eq_origin ho h).2 fun i => norm_eq_zero.1 (e i), of_ev]
theorem comap_cpt [Nonempty Y] {f : X → Y} (hf : D.IsMor E ⊤ f) (y : X) : (cpt D y).comap (Hol.pull D E f) = cpt E (f y) :=
  Pt.ext fun s => congrArg norm (Hol.ev_pull hf y s)
theorem van {f : X → Y} (hf : D.IsMor E ⊤ f) {o : Y} (ho : E.rad o = 0) (h : x ∈ spec D) (e : ∀ i, x (Hol.mk D fun y => E.T (f y) i 1) = 0)
    {g} (hg : g ∈ E.hol) (g0 : g o = 0) {s} (hs : ∀ y, Hol.ev D y s = g (f y)) : x s = 0 := by
  have : Nonempty Y := ⟨o⟩
  rw [show s = Hol.pull D E f (Hol.mk E g) by ext; rw [hs, Hol.ev_pull hf, Hol.ev_mk hg], ← Pt.comap_apply,
    eq_origin ho (Hol.mapsTo_pull hf h) fun i => (congrArg x (by ext; rw [Hol.ev_pull hf, ev_coord, Hol.ev_mk (hf i 1)])).trans (e i)]
  simp [cpt, Hol.ev_mk hg, g0]
theorem disc_rad_zero : (𝔈.disc ι).rad 0 = 0 := rad_eq_zero.2 fun _ => LocalModelAction.T_zero 𝔈 one_ne_zero
theorem van_smul {f g : X → Λ.B1.X} (hf : D.IsMor Λ.B1.D ⊤ f) (h : x ∈ spec D) (k : K) {s t} (e : x t = 0)
    (ht : ∀ y, Hol.ev D y t = Λ.B1.D.T (f y) 0 1) (hs : ∀ y, Hol.ev D y s = Λ.B1.D.T (g y) 0 1) (hg : ∀ y, g y = k • f y) : x s = 0 :=
  van hf Λ.B1.rad_zero h (Fin.forall_fin_one.2 ((congrArg x (by ext; rw [ht, Hol.ev_mk (hf 0 1)])).trans e))
    (mor_smul k isMor_id 0 1) (by simpa using rad_eq_zero.1 Λ.B1.rad_zero 0) fun y => by rw [hs, hg]; rfl
end PerfectoidCovers
open PerfectoidCovers

theorem comap_actE_cpt (k : K) (y) : (cpt _ y).comap (dilationPullback Λ k) = cpt _ (k • y) := PerfectoidCovers.comap_cpt (mor_smul k Disc.isMor_id) y
theorem gap_symm {x} (hx : x ∈ spec (LegDisc Λ J)) {i j} {k : K} (hk : k ≠ 0) (h : x (gap Λ i j k) = 0) : x (gap Λ j i k⁻¹) = 0 :=
  van_smul (mor_gap i j k) hx (-k⁻¹) h (ev_gap k i j) (ev_gap _ j i) fun y => by rw [neg_smul, smul_sub, inv_smul_smul₀ hk, neg_sub]
theorem gap_lE {x} (hx : x ∈ spec (LegDisc Λ J)) {i j} {k : K} (h : x (gap Λ i j k) = 0) (σ) :
    x (legAt Λ i (lE Λ σ) - cEmb σ k • legAt Λ j (lE Λ σ)) = 0 :=
  van (mor_gap i j k) Λ.B1.rad_zero hx (Fin.forall_fin_one.2 h) (Disc.mem_hol (Λ.B1.q_mem (cEmb σ))) (by simpa using Λ.B1.q_smul (cEmb σ) 0 0)
    fun y => by rw [sub_eq_add_neg (y i), ← neg_smul, Cover.q_add, Cover.q_smul]; simp [Legs.l, sub_eq_add_neg]
theorem gap_zero (i j : J) : gap Λ i j 0 = Hol.coord _ i 1 := by ext; simp; rfl
theorem lE_of_gap {x} (hx : x ∈ spec (LegDisc Λ J)) {i j} {k : K} (h : x (gap Λ i j k) = 0) (σ) :
    x (legAt Λ i (lE Λ σ)) = ‖k‖ * x (legAt Λ j (lE Λ σ)) := by
  rw [sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_sub_map_le_sub x _ _).trans (gap_lE hx h σ).le)), x.smul, LF.norm_emb]
theorem lE_of_coord {x} (hx : x ∈ spec (LegDisc Λ J)) {j} (h : x (Hol.coord _ j 1) = 0) (σ) : x (legAt Λ j (lE Λ σ)) = 0 := by
  rw [← gap_zero j j] at h; rw [lE_of_gap hx h, norm_zero, zero_mul]

variable (g h : GL (Fin N) K) (u : J → Kˣ) (w : Equiv.Perm J)
theorem PerfectoidCovers.gap_eq_zero_of_actP_gap_eq_zero {x} (hx : x ∈ spec (LegDisc Λ J)) {i j} {k : K} (h : x (monomialPullback Λ u w (gap Λ i j k)) = 0) :
    x (gap Λ (w i) (w j) ((u i)⁻¹.1 * (k * u j))) = 0 :=
  van_smul ((mor_gap i j k).comp (isMor_smul_perm_legDisc u w)) hx (u i)⁻¹.1 h (by simp) (ev_gap _ _ _) fun y => by simp [smul_sub, smul_smul]
theorem mapsTo_legged : Set.MapsTo (Pt.comap (monomialPullback Λ u w)) (NonzeroLegsLocus Λ _) (NonzeroLegsLocus Λ _) := fun x hx =>
  ⟨mapsTo_comap_actP u w hx.1, fun j e => hx.2 (w j) (by rw [← gap_zero j j] at e; simpa [gap_zero] using gap_eq_zero_of_actP_gap_eq_zero u w hx.1 e)⟩
theorem mapsTo_apart : Set.MapsTo (Pt.comap (monomialPullback Λ u w)) (Apart Λ _) (Apart Λ _) := fun _ hx =>
  ⟨mapsTo_legged u w hx.1, fun i j ne k e => hx.2 _ _ (w.injective.ne ne) ((u i)⁻¹ * (k * u j)) (gap_eq_zero_of_actP_gap_eq_zero u w hx.1.1 e)⟩
theorem openIn_legged (J : Type) [Fintype J] : OpenIn (NonzeroLegsLocus Λ J) (spec _) :=
  ⟨{x | ∀ j, x (Hol.coord _ j 1) ≠ 0}, by rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_ne.preimage (Pt.continuous_val _), rfl⟩
theorem openIn_invertibleLocus : OpenIn (InvertibleLocus F N) (spec _) :=
  ⟨{x | ∀ σ, x (lY F N σ).det ≠ 0}, by rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_ne.preimage (Pt.continuous_val _), rfl⟩
theorem isSpace_invertibleLocus : IsSpace (InvertibleLocus F N) := (isSpace_spec _).openIn openIn_invertibleLocus
theorem isClosed_tri : IsClosed (Tri F N) := by
  simp only [Tri, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const
theorem actY_det_eq_smul (σ) : twoSidedMulPullback F g h (lY F N σ).det = cEmb σ (g.det * h.det : Kˣ) • (lY F N σ).det := by
  have e (g : GL (Fin N) K) : (g.1.map (algebraMap ℂ_[p] (Hol (MatrixDisc F N)) ∘ cEmb σ)).det = algebraMap _ _ (cEmb σ g.det) :=
    (((algebraMap ℂ_[p] (Hol (MatrixDisc F N))).comp (cEmb σ).toRingHom).map_det g.1).symm
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_actY_lY, Matrix.det_mul, Matrix.det_mul, e, e, Algebra.smul_def, Units.val_mul, map_mul, map_mul, mul_right_comm]
theorem mapsTo_invertibleLocus : Set.MapsTo (Pt.comap (twoSidedMulPullback F g h)) (InvertibleLocus F N) (InvertibleLocus F N) := fun x hx => ⟨mapsTo_comap_actY g h hx.1, fun σ => by
  rw [Pt.comap_apply, actY_det_eq_smul, x.smul]; exact mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero _).2 (Units.ne_zero _))) (hx.2 σ)⟩
variable {g h} in
theorem mapsTo_tri (hg : g.1.BlockTriangular id) (hh : h.1.BlockTriangular id) :
    Set.MapsTo (Pt.comap (twoSidedMulPullback F g h)) (spec _ ∩ Tri F N) (Tri F N) := fun x hx i hi => by
  let I := {j : F.Idx N // j.2.2 < j.2.1}
  refine van (D := MatrixDisc F N) (E := 𝔈.disc I) (f := fun y j => y j.1) (fun j => Disc.T_mem (D := MatrixDisc F N) j.1) disc_rad_zero hx.1 (fun j => hx.2 j.1 j.2)
    (mor_lin (.of fun i (j : I) => F.mulMat g.1 h.1 i j.1) i 1) ?_ fun y => ?_
  · simpa [Disc.power, Curve.lin] using LocalModelAction.T_zero 𝔈 one_ne_zero
  rw [eval_actY, PerfectoidCovers.ev_coord]
  refine congrArg (𝔈.D.T · () 1) (Fintype.sum_of_injective (Subtype.val : I → _) Subtype.val_injective _ _ (fun j hj => ?_) fun _ => rfl).symm
  have : ¬j.2.2 < j.2.1 := fun k => hj ⟨⟨j, k⟩, rfl⟩
  rcases (by omega : j.2.1 < i.2.1 ∨ i.2.2 < j.2.2) with k | k
  · simp [Model.mulMat, hg k]
  · simp [Model.mulMat, hh k]
end ArtinSoluble.L.BerkovichSpaces
