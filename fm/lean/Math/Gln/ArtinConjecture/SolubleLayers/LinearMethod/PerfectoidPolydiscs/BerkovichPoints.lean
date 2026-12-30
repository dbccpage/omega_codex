import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.BerkovichTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.PolydiscValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
theorem Pt.isCompact_le (B : R → ℝ) : IsCompact {x : Pt p R | ∀ a, x a ≤ B a} := by
  rw [isEmbedding.isCompact_iff]
  have cl : IsClosed {v : R → ℝ | (∀ a b, v (a * b) = v a * v b ∧ v (a + b) ≤ max (v a) (v b)) ∧ ∀ c, v (algebraMap ℂ_[p] R c) = ‖c‖} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    refine .inter (isClosed_iInter fun a => isClosed_iInter fun b => .inter (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_))
      (isClosed_iInter fun c => isClosed_eq ?_ ?_) <;> fun_prop
  refine (congrArg IsCompact (Set.ext fun v => ⟨?_, ?_⟩)).mp ((isCompact_Icc (a := 0) (b := B)).inter_right cl)
  · exact fun ⟨h, k, c⟩ => ⟨⟨v, h.1, fun a b => (k a b).1, fun a b => (k a b).2, c⟩, h.2, rfl⟩
  · rintro ⟨x, h, rfl⟩; exact ⟨⟨x.nonneg, h⟩, fun a b => ⟨map_mul x a b, x.add_le a b⟩, x.const⟩
theorem Pt.isCompact_iff : IsCompact Z ↔ IsClosed Z ∧ ∀ a, ∃ B, ∀ x ∈ Z, x a ≤ B := by
  refine ⟨fun h => ⟨h.isClosed, fun a => (h.image (continuous_val a)).bddAbove.imp fun _ k x hx => k ⟨x, hx, rfl⟩⟩, fun ⟨c, h⟩ => ?_⟩
  choose B h using h
  exact (isCompact_le B).of_isClosed_subset c fun x hx a => h a x hx
theorem BerkovichPoints.isCompact_times (h : IsCompact Z) (h' : IsCompact Z') : IsCompact (times Z Z') := by
  rw [Pt.isCompact_iff] at h h' ⊢
  refine ⟨(h.1.preimage (Pt.continuous_comap _)).inter (h'.1.preimage (Pt.continuous_comap _)), fun t => ?_⟩
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add s t a b => exact ⟨_, fun x hx => (x.add_le s t).trans (max_le_max (a.choose_spec x hx) (b.choose_spec x hx))⟩
  | tmul a b =>
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro (h.2 a) (h'.2 b)
    exact ⟨A * B, fun x hx => by
      simpa [← map_mul x, -map_mul] using mul_le_mul (hA _ hx.1) (hB _ hx.2) (Pt.nonneg _ _) ((Pt.nonneg _ _).trans (hA _ hx.1))⟩

theorem Pt.exists_geo (x : Pt p R) : ∃ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ = x := BerkovichPoints.exists_geo x

instance Pt.near_neBot (x : Pt p R) : x.near.NeBot := by
  obtain ⟨U, hom, -, lim⟩ := BerkovichPoints.exists_classical x
  exact U.neBot.mono (le_iInf fun P => ((lim _).congr' ((hom.eval id P).mono fun _ => congrArg norm)).le_comap)

theorem Pt.exists_lift {Ω : Geo p} (φ : R →ₐ[ℂ_[p]] Ω) (y : Pt p S) (h : y.comap f = .of φ) :
    ∃ (Ω' : Geo p) (i : Ω →ₐ[ℂ_[p]] Ω') (ψ : S →ₐ[ℂ_[p]] Ω'), (∀ a, ‖i a‖ = ‖a‖) ∧ .of ψ = y ∧ ψ.comp f = i.comp φ := by
  obtain ⟨F, j, i, hj, hi, e⟩ := BerkovichPoints.amalgamate (y.ev.comp f) φ (by rw [← comap_of, of_ev, h])
  exact ⟨F, i, j.comp y.ev, hi, by ext; simp [hj], AlgHom.ext e⟩

theorem Pt.exists_le (μ : RingSeminorm R) (na : IsNonarchimedean μ) (const : ∀ c, μ (algebraMap ℂ_[p] R c) = ‖c‖) (g : R) :
    ∃ x : Pt p R, (∀ a, x a ≤ μ a) ∧ x g = smoothingFun μ g := by
  have one : μ 1 = 1 := by simpa using const 1
  have ex {g} := BerkovichPoints.exists_max (μ := smoothingSeminorm μ one.le na) (g := g) (fun c => (smoothingFun_le_self μ _).trans (const c).le)
    (isNonarchimedean_smoothingFun μ one.le na) (isPowMul_smoothingFun μ one.le)
  suffices ∃ x : Pt p R, (∀ a, x a ≤ smoothingFun μ a) ∧ x g = smoothingFun μ g from
    this.imp fun x h => ⟨fun a => (h.1 a).trans (smoothingFun_le_self μ a), h.2⟩
  refine (lt_or_ge 0 (smoothingFun μ g)).elim ex fun z => (@ex 1 ?_).imp fun x h => ⟨h.1, (h.1 g).antisymm (z.trans (x.nonneg g))⟩
  exact one_pos.trans_eq ((smoothingFun_apply_of_map_mul_eq_mul μ one.le (by simp [one])).trans one).symm

theorem Pt.exists_near_one (μ : RingSeminorm R) (na : IsNonarchimedean μ) (const : ∀ c, μ (algebraMap ℂ_[p] R c) ≤ ‖c‖) {I : Ideal R}
    (h : ∀ x : Pt p R, (∀ a, x a ≤ μ a) → ∃ a ∈ I, x a ≠ 0) : ∃ a ∈ I, μ (1 - a) < 1 := by
  contrapose! h; exact BerkovichPoints.exists_zero const na h

theorem Pt.ax (y : Pt p S) {s : S} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (Ω : Geo p) (ψ ψ' : S →ₐ[ℂ_[p]] Ω), .of ψ = y → .of ψ' = y → ψ.comp f = ψ'.comp f → ‖ψ s - ψ' s‖ ≤ ε) :
    ∃ a b, y (f b * s - f a) < p ^ 3 * ε * y (f b) := by
  obtain ⟨Ω, ψ, rfl⟩ := y.exists_geo
  obtain ⟨x, hx⟩ : ∃ x, of (ψ.comp f) = x := ⟨_, rfl⟩
  let _ := algebraH _ hx
  have : IsScalarTower ℂ_[p] x.H Ω := .of_algHom (liftH _ hx)
  have e (a) : algebraMap x.H Ω (x.ev a) = ψ (f a) := liftH_ev _ hx a
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨c, c1, c2⟩ := Ser.exists_norm_btwn p hε (lt_mul_of_one_lt_left hε p1)
  rw [← norm_algebraMap' Ω] at c1 c2
  obtain ⟨z, hz⟩ := BerkovichPoints.ax_field x.H (s := ψ s) (hε.trans c1) fun F i j hi hj ij => (dist_eq_norm _ _).trans_lt
    ((h F (i.comp ψ) (j.comp ψ) (ext fun _ => hi _) (ext fun _ => hj _) (AlgHom.ext fun a => by simpa [e] using ij (x.ev a))).trans_lt c1)
  obtain ⟨a, b, b0, d⟩ := x.exists_frac_near z (mul_pos (pow_pos (one_pos.trans p1) 2) (hε.trans c1))
  rw [← norm_algebraMap' Ω, map_sub, map_div₀, e, e, ← dist_eq_norm] at d
  replace b0 : ψ (f b) ≠ 0 := by simpa [← hx] using b0
  have := (BerkovichPoints.dist_le hz d.le).trans_lt (mul_lt_mul_of_pos_left c2 (by positivity))
  rw [dist_eq_norm, sub_div' b0, norm_div, div_lt_iff₀ (norm_pos_iff.2 b0), ← mul_assoc, ← pow_succ, mul_comm (ψ s)] at this
  exact ⟨a, b, by simpa using this⟩

theorem IsSpace.openIn {U : Set (Pt p R)} (h : IsSpace Z) (hU : OpenIn U Z) : IsSpace U := by
  obtain ⟨V, o, rfl⟩ := hU
  intro x hx
  obtain ⟨K, s, c, n⟩ := h x hx.1
  obtain ⟨W, m, cl, sub⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds hx.2)
  exact ⟨_, Set.inter_subset_inter s sub, c.inter_right cl, inter_mem (nhdsWithin_mono _ Set.inter_subset_left n) (nhdsWithin_le_nhds m)⟩

theorem IsSpace.closedIn {V : Set (Pt p R)} (h : IsSpace Z) (hV : ClosedIn V Z) : IsSpace V := by
  obtain ⟨V, cl, rfl⟩ := hV
  intro x hx
  obtain ⟨K, s, c, n⟩ := h x hx.1
  exact ⟨_, Set.inter_subset_inter_left _ s, c.inter_right cl,
    inter_mem (nhdsWithin_mono _ Set.inter_subset_left n) (mem_of_superset self_mem_nhdsWithin Set.inter_subset_right)⟩

theorem IsSpace.times (h : IsSpace Z) (h' : IsSpace Z') : IsSpace (times Z Z') := fun x hx => by
  obtain ⟨K, s, c, n⟩ := h _ hx.1
  obtain ⟨K', s', c', n'⟩ := h' _ hx.2
  exact ⟨BerkovichSpaces.times K K', fun _ h => ⟨s h.1, s' h.2⟩, BerkovichPoints.isCompact_times c c', inter_mem
    ((Pt.continuous_comap _).continuousWithinAt.tendsto_nhdsWithin (s := BerkovichSpaces.times Z Z') (fun _ h => h.1) n)
    ((Pt.continuous_comap _).continuousWithinAt.tendsto_nhdsWithin (s := BerkovichSpaces.times Z Z') (fun _ h => h.2) n')⟩

theorem IsProper.isIso (h : IsProper f Z' Z)
    (geo : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ∃! ψ : S →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z' ∧ ψ.comp f = φ) : IsIso f Z' Z := by
  have uniq {Ω : Geo p} {ψ ψ' : S →ₐ[ℂ_[p]] Ω} (a : Pt.of ψ ∈ Z') (b : Pt.of ψ' ∈ Z') (e : ψ'.comp f = ψ.comp f) : ψ = ψ' :=
    (geo Ω (ψ.comp f) (h.maps a)).unique ⟨a, rfl⟩ ⟨b, e⟩
  refine ⟨h, ⟨h.maps, fun x hx y hy e => ?_, fun x hx => ?_⟩, fun y hy s ε hε => ?_⟩
  · obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨F, i, ψ, hi, rfl, e'⟩ := Pt.exists_lift (φ.comp f) y e.symm
    rw [← show Pt.of (i.comp φ) = .of φ from Pt.ext fun _ => hi _] at hx ⊢
    rw [uniq hx hy e']
  · obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨ψ, m, rfl⟩ := (geo Ω φ hx).exists
    exact ⟨_, m, rfl⟩
  · have p0 : (0 : ℝ) < p ^ 3 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) 3
    rw [← mul_div_cancel₀ ε p0.ne']
    exact y.ax (div_pos hε p0) fun Ω ψ ψ' a b e => by rw [uniq (a ▸ hy) (b ▸ hy) e.symm]; simpa using (div_pos hε p0).le


variable {ι κ X Y : Type} [Fintype ι] [Fintype κ] (D : Disc p ι X) (E : Disc p κ Y)
theorem isCompact_ball {ρ : ℝ} (h : ρ < 1) : IsCompact (ball D ρ) := by
  refine Pt.isCompact_iff.2 ⟨?_, fun f => (Disc.exists_bound (Hol.mem D f) h).imp fun B k x hx => hx f B k⟩
  simp only [ball, Set.setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (Pt.continuous_val f) continuous_const

theorem mem_ball_iff {ρ : ℝ} (h : ρ ∈ Set.Ioo 0 1) {x} : x ∈ ball D ρ ↔ x ∈ spec D ∧ ∀ i, x (Hol.coord D i 1) ≤ ρ := 
  ⟨fun k => ⟨BerkovichPoints.mem_spec.2 ⟨ρ, h, k⟩, BerkovichPoints.coord_le k⟩, fun k => BerkovichPoints.mem_ball h k.1 k.2⟩

theorem ball_subset_closure {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ < ρ') (h1 : ρ' < 1) : ball D ρ ⊆ closure (cpt D '' {x | D.rad x ≤ ρ'}) := by
  obtain ⟨c, c1, c2⟩ := Ser.exists_norm_btwn p h0 h
  exact fun x hx => closure_mono (Set.image_mono fun _ k => le_trans k c2.le) (BerkovichPoints.ball_subset (c2.trans h1) (BerkovichPoints.ball_mono c1.le hx))

theorem ball_eq_closure {ρ : ℝ} (h : ρ ∈ Set.Ioo 0 1) (hc : ∃ c : ℂ_[p], ‖c‖ = ρ) : ball D ρ = closure (cpt D '' {x | D.rad x ≤ ρ}) := by
  obtain ⟨c, rfl⟩ := hc
  exact (BerkovichPoints.ball_subset h.2).antisymm (closure_minimal (Set.image_subset_iff.2 fun x hx _ _ k => k x hx) (isCompact_ball D h.2).isClosed)
theorem BerkovichPoints.isOpen_lt (ρ : ℝ) : IsOpen {x : Pt p (Hol D) | ∀ i, x (Hol.coord D i 1) < ρ} := by
  rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun i => _root_.isOpen_lt (Pt.continuous_val _) continuous_const

theorem isSpace_spec : IsSpace (spec D) := fun x hx => by
  obtain ⟨ρ, h, lt⟩ := BerkovichPoints.exists_radius isCompact_singleton (Set.singleton_subset_iff.2 hx)
  exact ⟨ball D ρ, fun _ k => BerkovichPoints.mem_spec.2 ⟨ρ, h, k⟩, isCompact_ball D h.2,
    mem_nhdsWithin.2 ⟨_, BerkovichPoints.isOpen_lt D ρ, lt x rfl, fun y k => BerkovichPoints.mem_ball h k.2 fun i => (k.1 i).le⟩⟩

theorem cpt_mem (x : X) : cpt D x ∈ spec D := 
  BerkovichPoints.mem_spec.2 ((Ser.exists_rho (D.rad_lt x)).imp fun _ h => ⟨⟨h.1, h.2.1⟩, fun _ _ k => k x h.2.2⟩)

theorem existsUnique_point {Ω : Type} [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    (t : ι → AddChar (PInvertedNaturals p) Ω) (h : ∀ i, ‖t i 1‖ < 1) :
    ∃! φ : Hol D →ₐ[ℂ_[p]] Ω, .of φ ∈ spec D ∧ ∀ i a, φ (Hol.coord D i a) = t i a := by
  obtain ⟨ρ, h0, h1, le⟩ := Ser.exists_rho ((pi_norm_lt_iff one_pos).2 h)
  obtain ⟨φ, m, e, -⟩ := BerkovichPoints.exists_point D ⟨h0, h1⟩ t ((pi_norm_le_iff_of_nonneg h0.le).1 le)
  replace m := BerkovichPoints.mem_spec.2 ⟨ρ, ⟨h0, h1⟩, m⟩
  exact ⟨φ, ⟨m, e⟩, fun ψ k => BerkovichPoints.hom_ext k.1 m (by simp [e, k.2])⟩

variable [Nonempty Y]
variable {D E} {φ : X → Y}
theorem Hol.ev_pull (h : D.IsMor E ⊤ φ) (x : X) (g : Hol E) : Hol.ev D x (Hol.pull D E φ g) = Hol.ev E (φ x) g := by
  refine Classical.epsilon_spec (p := fun L : Hol E →ₐ[ℂ_[p]] Hol D => ∀ x f, ev D x (L f) = ev E (φ x) f) ?_ x g
  exact ⟨(AlgHom.pi fun x => ev E (φ x)).codRestrict (holAlg D) fun f => h.comp_mem (mem E f), fun _ _ => rfl⟩

theorem Hol.mapsTo_pull (h : D.IsMor E ⊤ φ) : Set.MapsTo (Pt.comap (Hol.pull D E φ)) (spec D) (spec E) := fun x hx => by
  obtain ⟨ρ, hρ, m⟩ := BerkovichPoints.mem_spec.1 hx
  obtain ⟨σ, σ1, le⟩ := h.rad_le hρ.2
  exact BerkovichPoints.mem_spec.2 ((Ser.exists_rho σ1).imp fun _ r => ⟨⟨r.1, r.2.1⟩, fun f B k => m _ B fun y hy => by
    rw [ev_pull h]; exact k _ ((le y hy).trans r.2.2)⟩)

variable (D E) in
theorem isIso_prod [Nonempty X] : IsIso (Algebra.TensorProduct.productMap (Hol.pull (D.prod E) D Prod.fst) (Hol.pull (D.prod E) E Prod.snd))
    (spec (D.prod E)) (times (spec D) (spec E)) := by
  have m1 := Hol.mapsTo_pull (Disc.isMor_fst (D := D) (E := E))
  have m2 := Hol.mapsTo_pull (Disc.isMor_snd (D := D) (E := E))
  have c1 (i a) : Hol.pull (D.prod E) D Prod.fst (Hol.coord D i a) = Hol.coord _ (.inl i) a := by
    ext; rw [Hol.ev_pull Disc.isMor_fst, BerkovichPoints.ev_coord, BerkovichPoints.ev_coord]; rfl
  have c2 (i a) : Hol.pull (D.prod E) E Prod.snd (Hol.coord E i a) = Hol.coord _ (.inr i) a := by
    ext; rw [Hol.ev_pull Disc.isMor_snd, BerkovichPoints.ev_coord, BerkovichPoints.ev_coord]; rfl
  generalize Hol.pull (D.prod E) D Prod.fst = f at *
  generalize Hol.pull (D.prod E) E Prod.snd = g at *
  have e1 := Algebra.TensorProduct.productMap_left f g
  have e2 := Algebra.TensorProduct.productMap_right f g
  generalize Algebra.TensorProduct.productMap f g = F at *
  subst e1 e2
  simp only [AlgHom.comp_apply] at c1 c2
  refine IsProper.isIso ⟨fun x hx => ⟨m1 hx, m2 hx⟩, fun V s c => ?_⟩ fun Ω φ ⟨h1, h2⟩ => ?_
  · obtain ⟨ρ, hρ, a⟩ := BerkovichPoints.exists_radius (D := D) (c.image (Pt.continuous_comap Algebra.TensorProduct.includeLeft)) 
      (by rintro _ ⟨_, h, rfl⟩; exact (s h).1)
    obtain ⟨σ, hσ, b⟩ := BerkovichPoints.exists_radius (D := E) (c.image (Pt.continuous_comap Algebra.TensorProduct.includeRight)) 
      (by rintro _ ⟨_, h, rfl⟩; exact (s h).2)
    simp only [Set.forall_mem_image, Pt.comap_apply, c1, c2] at a b
    have r : max ρ σ ∈ Set.Ioo 0 1 := ⟨lt_max_of_lt_left hρ.1, max_lt hρ.2 hσ.2⟩
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp ((isCompact_ball _ r.2).inter_right (c.isClosed.preimage (Pt.continuous_comap F)))
    exact and_congr_left fun h => (mem_ball_iff _ r).trans (and_iff_left
      (Sum.forall.2 ⟨fun i => le_max_of_le_left (c1 i 1 ▸ (a h i).le), fun i => le_max_of_le_right (c2 i 1 ▸ (b h i).le)⟩))
  refine (existsUnique_congr fun ψ => and_congr_right fun m => ?_).1 (existsUnique_point (D.prod E)
    (Sum.elim (BerkovichPoints.coords (φ.comp Algebra.TensorProduct.includeLeft)) (BerkovichPoints.coords (φ.comp Algebra.TensorProduct.includeRight)))
    (Sum.forall.2 ⟨BerkovichPoints.coord_lt h1, BerkovichPoints.coord_lt h2⟩))
  simp only [Sum.forall, ← c1, ← c2]
  exact ⟨fun e => Algebra.TensorProduct.ext (BerkovichPoints.hom_ext (m1 m) h1 e.1) (BerkovichPoints.hom_ext (m2 m) h2 e.2), by
    rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

variable (D) in
theorem BerkovichPoints.cpt_injective : Function.Injective (cpt D) := fun x y e => D.inj <| funext fun i => DFunLike.ext _ _ fun a => by
  simpa [cpt, sub_eq_zero] using DFunLike.congr_fun e (Hol.coord D i a - algebraMap _ _ (D.T y i a))
theorem BerkovichPoints.tendsto_cpt {I : Type} {l : Filter I} {x : I → X} {y} (h : ∀ i a, Tendsto (fun s => D.T (x s) i a) l (𝓝 (D.T y i a))) :
    Tendsto (cpt D ∘ x) l (𝓝 (cpt D y)) :=
  Pt.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun f => (Disc.tendsto_of_T (Hol.mem D f) h).norm)
variable {V : Type} [TopologicalSpace V] {z : ι → X → ℂ_[p]} {v : V → X}
theorem zeros_eq (h : D.IsZeros z v) : {x ∈ spec D | ∀ i, x (Hol.mk D (z i)) = 0} = Set.range (cpt D ∘ v) := by
  refine Set.Subset.antisymm (fun x ⟨m, e⟩ => ?_) (Set.range_subset_iff.2 fun a => ⟨cpt_mem D _, by simp [cpt, Hol.ev_mk (h.mem _), h.zero]⟩)
  obtain ⟨ρ, hρ, m⟩ := BerkovichPoints.mem_spec.1 m
  obtain ⟨σ, lt, σ1⟩ := exists_between hρ.2
  have := ball_subset_closure D hρ.1 lt σ1 m
  rw [mem_closure_iff_clusterPt, ← map_principal] at this
  obtain ⟨U, le, lim⟩ := mapClusterPt_iff_ultrafilter.1 this
  refine (h.near σ σ1 U (le_principal_iff.1 le) fun i => tendsto_zero_iff_norm_tendsto_zero.2 ?_).imp fun a k =>
    tendsto_nhds_unique (BerkovichPoints.tendsto_cpt (x := id) k) lim
  simpa [Function.comp_def, cpt, Hol.ev_mk (h.mem i), e] using ((Pt.continuous_val (Hol.mk D (z i))).tendsto x).comp lim

theorem exists_isTube (h : D.IsZeros z v) {Ψ : V → ℂ_[p]} (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) :
    ∃ g, IsTube (spec D) (fun i => Hol.mk D (z i)) (cpt D ∘ v) Ψ g := by
  classical
  have cont : Continuous (cpt D ∘ v) := continuous_iff_continuousAt.2 fun a => BerkovichPoints.tendsto_cpt fun i b => (h.cont i b).tendsto a
  have inj := (BerkovichPoints.cpt_injective D).comp h.inj
  obtain ⟨ρ, hρ, lt⟩ := BerkovichPoints.exists_radius (IsCompact.image h2 cont) (Set.image_subset_iff.2 fun _ _ => cpt_mem D _)
  have prop : IsCompact {a | ∀ i, (cpt D ∘ v) a (Hol.coord D i 1) ≤ ρ} := by simpa [cpt, BerkovichPoints.rad_le hρ.1.le] using h.proper ρ hρ.2
  have zer := (zeros_eq h).subset
  generalize cpt D ∘ v = w at *
  have ex (a : tsupport Ψ) : ∃ U ∈ 𝓝 (w a), IsClosed U ∧ (∀ x ∈ U, ∀ i, x (Hol.coord D i 1) ≤ ρ) ∧ ∀ b, w b ∈ U → Ψ b = Ψ a := by
    obtain ⟨U, m, cl, s⟩ := exists_mem_nhds_isClosed_subset (((BerkovichPoints.isOpen_lt D ρ).sdiff
      ((prop.diff (h1.isOpen_fiber (Ψ a))).image cont).isClosed).mem_nhds (x := w a) ⟨lt _ ⟨a, a.2, rfl⟩, fun k => (inj.mem_set_image.1 k).2 rfl⟩)
    exact ⟨U, m, cl, fun x hx i => ((s hx).1 i).le, fun b hb => by_contra fun n => (s hb).2 ⟨b, ⟨fun i => ((s hb).1 i).le, n⟩, rfl⟩⟩
  choose U m cl le eq using ex
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover h2 (fun a => w ⁻¹' interior (U a)) (fun _ => isOpen_interior.preimage cont)
    fun a ha => Set.mem_iUnion.2 ⟨⟨a, ha⟩, mem_interior_iff_mem_nhds.2 (m ⟨a, ha⟩)⟩
  have ex (x) : ∃ c, (∃ a ∈ s, x ∈ U a ∧ Ψ a = c) ∨ (∀ a ∈ s, x ∉ U a) ∧ c = 0 := by
    by_cases! k : ∃ a ∈ s, x ∈ U a
    exacts [k.elim fun a k => ⟨_, .inl ⟨a, k.1, k.2, rfl⟩⟩, ⟨0, .inr ⟨k, rfl⟩⟩]
  choose g hg using ex
  have near (x) : ∀ᶠ y in 𝓝 x, ∀ a ∈ s, y ∈ U a → x ∈ U a := (eventually_all_finset s).2 fun a _ =>
    (eventually_imp_distrib_left.2 ((cl a).isOpen_compl.eventually_mem (x := x))).mono fun _ => not_imp_not.1
  have loc (b) : ∀ᶠ y in 𝓝 (w b), g y = Ψ b := by
    have : ∀ᶠ y in 𝓝 (w b), Ψ b ≠ 0 → ∃ a ∈ s, y ∈ U a := eventually_imp_distrib_left.2 fun n => by
      obtain ⟨a, ha, k⟩ := Set.mem_iUnion₂.1 (hs (subset_closure n))
      exact eventually_of_mem (mem_interior_iff_mem_nhds.1 k) fun _ k => ⟨a, ha, k⟩
    filter_upwards [near (w b), this] with y n k
    obtain ⟨a, ha, m, e⟩ | ⟨o, e⟩ := hg y
    exacts [((eq a b (n a ha m)).trans e).symm, e.trans (not_imp_comm.1 k fun ⟨a, ha, m⟩ => o a ha m).symm]
  refine ⟨g, ((s.finite_toSet.image (Ψ ·.1)).insert 0).subset (Set.range_subset_iff.2 fun x => (hg x).symm.imp And.right fun ⟨a, k⟩ => ⟨a, k.1, k.2.2⟩),
    fun b => (loc b).self_of_nhds, ⟨ball D ρ, fun _ k => BerkovichPoints.mem_spec.2 ⟨ρ, hρ, k⟩, isCompact_ball D hρ.2, fun x hx => (near x).mono fun y n =>
      ((hg y).resolve_left fun ⟨a, ha, m, _⟩ => hx.2 (BerkovichPoints.mem_ball hρ hx.1 (le a x (n a ha m)))).2⟩, fun x hx e => ?_⟩
  obtain ⟨b, rfl⟩ := zer ⟨hx, e⟩
  rw [(loc b).self_of_nhds]; exact loc b

end ArtinSoluble.L.BerkovichSpaces
