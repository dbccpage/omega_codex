import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Uniformity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HoledDiscs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
open Filter Topology Set
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω Ω' : Geo p} (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)} {Z' : Set (Pt p S)}

variable (Λ) in
theorem perfDisc (hZ : IsSpace Z) :
    IsPerfDisc includeLeft ((includeRight (R := ℂ_[p]) (A := R)).toMonoidHom.compAddChar (BerkovichPoints.coordChar Λ.B1.D 0)) (times Z (spec Λ.B1.D)) Z where
  base := hZ
  image := (image_subset_iff.2 fun _ h => h.1).antisymm fun z h => by
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    obtain ⟨ψ, m, -⟩ := existsUnique_point Λ.B1.D (fun i => (algebraMap ℂ_[p] Ω).toMonoidHom.compAddChar (Λ.B1.D.T 0 i))
      fun i => by simpa using Λ.B1.D.lt 0 i
    exact ⟨_, mem_times h m.1, by rw [Pt.comap_of, productMap_left]⟩
  lt _ h := BerkovichPoints.coord_lt h.2 0
  compact V le c ρ hρ := by
    convert BerkovichPoints.isCompact_times c (isCompact_ball Λ.B1.D hρ.2)
    exact Set.ext fun _ => ⟨fun h => ⟨h.1.2, BerkovichPoints.mem_ball hρ h.1.1.2 (Fin.forall_fin_one.2 h.2)⟩,
      fun h => ⟨⟨⟨le h.1, ball_le hρ h.2⟩, h.1⟩, BerkovichPoints.coord_le h.2 0⟩⟩
  dense B hl hr y hy y' hy' a ε hε := by
    suffices ∃ b : ℕ → _, (∀ n, b n ∈ B) ∧ ∀ y ∈ times Z (spec Λ.B1.D), Tendsto (fun n => y (a - b n)) atTop (𝓝 0) by
      obtain ⟨b, m, t⟩ := this
      obtain ⟨n, h⟩ := (((t y hy).eventually_lt_const hε).and ((t y' hy').eventually_lt_const hε)).exists
      exact ⟨_, m n, h⟩
    induction a with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b =>
      obtain ⟨a, ma, ta⟩ := a
      obtain ⟨b, mb, tb⟩ := b
      exact ⟨_, fun n => B.add_mem (ma n) (mb n), fun y h => squeeze_zero (fun _ => y.nonneg _)
        (fun n => by rw [add_sub_add_comm]; exact y.add_le _ _) (((ta y h).max (tb y h)).trans_eq (by rw [max_self]))⟩
    | tmul a f =>
      obtain ⟨g, m, null⟩ := BerkovichPoints.exists_seq f
      have (n : ℕ) : 1 ⊗ₜ g n ∈ B := (Submodule.span_le (p := (B.comap includeRight).toSubmodule)).2
        (range_subset_iff.2 fun a => by rw [BerkovichPoints.mono, Fin.prod_univ_one]; exact hr _) (m n)
      refine ⟨_, fun n => B.mul_mem (hl a) (this n), fun y h => ?_⟩
      obtain ⟨Ω, φ, rfl⟩ := y.exists_geo
      obtain ⟨ρ, hρ, k⟩ := BerkovichPoints.mem_spec.1 h.2
      simpa [TensorProduct.tmul_sub, mul_sub, ← map_mul φ] using ((BerkovichPoints.Under.tendsto (L := φ.comp includeRight) k hρ.2 _ null).const_mul (φ (a ⊗ₜ 1))).norm
  full y h := by
    obtain ⟨Ω, ψ, rfl⟩ := y.exists_geo
    refine ⟨Ω, ψ, rfl, fun τ lt => ?_⟩
    obtain ⟨χ, ⟨m, e⟩, -⟩ := existsUnique_point Λ.B1.D (fun _ => τ) fun _ => lt
    exact ⟨_, mem_times (φ := ψ.comp includeLeft) h.1 m, productMap_left _ _, by simp [BerkovichPoints.coordChar, e, ← Algebra.TensorProduct.one_def]⟩

theorem dlog_cocycle {r : ℝ} {a : R} (h : ∀ x ∈ Z, r < x a) : deRhamComplex.Cocycle Z 1 (AlexanderSpanierDeRhamCochain.dlog r a) := by
  have e (φ : AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.D φ = deRhamComplex.d φ := rfl
  refine ⟨?_, fun x m => ?_, fun _ _ => by simp [← e, AlexanderSpanierDeRhamCochain.D_dlog]⟩ <;> rw [AlexanderSpanierDeRhamCochain.dlog, e]
  · rw [show (1 : ℤ) = 0 + (0 + 1) from rfl, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.var]; exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) (isSoft_deRham.d_deg _ _ (AlexanderSpanierDeRhamCochain.deg_fn _))
  · exact AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv (h x m)) (isSoft_deRham.d_reg _ _ (AlexanderSpanierDeRhamCochain.reg_var _))

theorem proper_sec {f : R →ₐ[ℂ_[p]] S} {g : S →ₐ[ℂ_[p]] R} (e : g.comp f = .id _ _) (hf : MapsTo (Pt.comap f) Z' Z) (hg : MapsTo (Pt.comap g) Z Z') :
    IsProper g Z Z' := ⟨hg, fun V le c => by
  convert (c.image (Pt.continuous_comap f)).inter_right (c.isClosed.preimage (Pt.continuous_comap g))
  exact Set.ext fun x => and_congr_left fun h => ⟨fun _ => ⟨_, h, by rw [Pt.comap_comap, e]; rfl⟩, fun ⟨_, m, e⟩ => e ▸ hf (le m)⟩⟩

variable {J : Type} [Fintype J] (Z) (ι : Ω →ₐ[ℂ_[p]] R) (ρ : ℝ) (m : ℕ) (χ : J → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω)

def holedPerfectoidBall : Set (Pt p (R ⊗[ℂ_[p]] Hol Λ.B1.D)) := times Z (ball Λ.B1.D ρ) ∩ {z | ∀ j, ρ ≤ z (1 ⊗ₜ rt Λ m - ι (χ j (rt Λ m)) ⊗ₜ 1)}

def Clear (b : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω) : Prop := .of b ∈ ball Λ.B1.D ρ ∧ ∀ j, ρ ≤ ‖b (rt Λ m) - χ j (rt Λ m)‖

variable {Z ι ρ m χ}

theorem above_holedPerfectoidBall {V} (le : V ⊆ Z) : above includeLeft (holedPerfectoidBall Z ι ρ m χ) V = holedPerfectoidBall V ι ρ m χ :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨le h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩⟩

theorem proper_holedPerfectoidBall (h : ρ < 1) : IsProper includeLeft (holedPerfectoidBall Z ι ρ m χ) Z := ⟨fun _ h => h.1.1, fun V le c => by
  rw [above_holedPerfectoidBall le, holedPerfectoidBall, setOf_forall]
  exact (BerkovichPoints.isCompact_times c (isCompact_ball _ h)).inter_right (isClosed_iInter fun _ => isClosed_le continuous_const (Pt.continuous_val _))⟩

theorem Clear.maps {b} (h : Clear ρ m χ b) (hι : ∀ x ∈ Z, ∀ a, x (ι a) = ‖a‖) :
    MapsTo (Pt.comap (productMap (.id _ _) (ι.comp b))) Z (holedPerfectoidBall Z ι ρ m χ) := fun x hx =>
  ⟨⟨by rwa [Pt.comap_comap, productMap_left], mem_of_eq_of_mem (by ext; simp [hι x hx]) h.1⟩, fun j => by simpa [← hι x hx] using h.2 j⟩

theorem comp_mem {i : Ω →ₐ[ℂ_[p]] Ω'} (hi : ∀ a, ‖i a‖ = ‖a‖) {φ : R →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ Z) : .of (i.comp φ) ∈ Z :=
  mem_of_eq_of_mem (Pt.ext fun _ => hi _) h

theorem homotopy (hι : ∀ x ∈ Z, ∀ a, x (ι a) = ‖a‖) (hρ : ρ ∈ Ioo 0 1) (pρ : ‖(p : ℂ_[p])‖ < ρ) (mem : ∀ j, .of (χ j) ∈ ball Λ.B1.D ρ)
    (sep : ∀ i j, i ≠ j → ρ ≤ ‖χ i (rt Λ m) - χ j (rt Λ m)‖) {V k ω} (le : V ⊆ Z) (hV : IsSpace V) (c : deRhamComplex.Closed (holedPerfectoidBall V ι ρ m χ) k ω) :
    ∃ (φ : AlexanderSpanierDeRhamCochain p R) (ψ : J → AlexanderSpanierDeRhamCochain p R), (∀ j, deRhamComplex.Closed V (k - 1) (ψ j)) ∧ ∀ b, Clear ρ m χ b → ∃ κ : J → AlexanderSpanierDeRhamCochain p Ω, (∀ j, deRhamComplex.Cocycle Z 1 (AlexanderSpanierDeRhamCochain.map ι (κ j))) ∧
      deRhamComplex.Exact V k (AlexanderSpanierDeRhamCochain.map (productMap (.id _ _) (ι.comp b)) ω - (φ + ∑ j, ψ j * AlexanderSpanierDeRhamCochain.map ι (κ j))) := by
  obtain ⟨n, ⟨η, cη, ex⟩, hn⟩ := (((perfDisc Λ hV).exists_level (fun _ h => ⟨h.1.1, ball_le hρ h.1.2⟩) (proper_holedPerfectoidBall hρ.2) c).and
    (eventually_ge_atTop m)).exists
  have im := (perfDisc Λ hV).image_level n
  generalize hL : Top.level (includeLeft : R →ₐ[ℂ_[p]] R ⊗[ℂ_[p]] Hol Λ.B1.D) _ n = L at im cη ex
  have LX : L .X = 1 ⊗ₜ rt Λ n := hL ▸ Polynomial.aevalTower_X _ _
  have LC (a) : L (.C a) = a ⊗ₜ 1 := hL ▸ Polynomial.aevalTower_C _ _ a
  have LA : L.comp Polynomial.CAlgHom = includeLeft := AlgHom.ext LC
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have root (n : ℕ) : ∃ r > 0, r ^ p ^ n = ρ := ⟨_, Real.rpow_pos_of_pos hρ.1 _, Real.rpow_inv_natCast_pow hρ.1.le (NeZero.ne _)⟩
  obtain ⟨r, r0, er⟩ := root n
  obtain ⟨σ, σ0, eσ⟩ := root (m + n)
  have σ1 : σ < 1 := (pow_lt_one_iff_of_nonneg σ0.le (NeZero.ne _)).1 (eσ.trans_lt hρ.2)
  have out {Ω : Geo p} {φ ψ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω} (a : .of φ ∈ ball Λ.B1.D ρ) (b : .of ψ ∈ ball Λ.B1.D ρ) :
      r ≤ ‖φ (rt Λ (m + n)) - ψ (rt Λ (m + n))‖ ↔ ρ ≤ ‖φ (rt Λ m) - ψ (rt Λ m)‖ := by
    rw [← near_iff pρ (ball_le hρ a) (ball_le hρ b) m n, ← er, pow_le_pow_iff_left₀ r0.le (norm_nonneg _) (NeZero.ne _)]
  have ins {z} (h : z ∈ spec Λ.B1.D) : z ∈ ball Λ.B1.D ρ ↔ z (rt Λ (m + n)) ≤ σ := by
    rw [mem_ball_iff _ hρ, and_iff_right h, Fin.forall_fin_one, ← root_pow_eq_coord (m + n), map_pow, ← eσ, pow_le_pow_iff_left₀ (z.nonneg _) σ0.le (NeZero.ne _)]
  have H : IsDiscWithHoles V σ (fun j => ι (χ j (rt Λ (m + n)))) fun _ => r :=
    ⟨hV, σ0, fun _ => ⟨r0, le_of_pow_le_pow_left₀ (NeZero.ne _) σ0.le ((er.trans eσ.symm).trans_le
      (pow_le_pow_of_le_one σ0.le σ1.le (Nat.pow_le_pow_right hp.out.pos le_add_self)))⟩,
      fun x h j => (hι x (le h) _).trans_le ((ins (ball_le hρ (mem j))).1 (mem j)),
      fun x h i j ne => by rw [← map_sub, hι x (le h), out (mem i) (mem j)]; exact sep i j ne⟩
  replace im : Pt.comap L '' holedPerfectoidBall V ι ρ m χ = discWithHoles V σ (fun j => ι (χ j (rt Λ (m + n)))) fun _ => r := by
    have key {z} (h : z ∈ times V (ball Λ.B1.D ρ)) (j) :
        r ≤ z (L (.X - .C (ι (χ j (rt Λ (m + n)))))) ↔ ρ ≤ z (1 ⊗ₜ rt Λ m - ι (χ j (rt Λ m)) ⊗ₜ 1) := by
      obtain ⟨Ω', φ, rfl⟩ := z.exists_geo
      simpa [LX, LC] using out (φ := φ.comp includeRight) h.2 (comp_mem (i := (φ.comp includeLeft).comp ι) (hι _ (le h.1)) (mem j))
    refine Subset.antisymm ?_ fun y h => ?_
    · rintro _ ⟨z, h, rfl⟩
      exact ⟨by rw [Pt.comap_comap, LA]; exact h.1.1, by rw [Pt.comap_apply, LX]; exact (ins (ball_le hρ h.1.2)).1 h.1.2, fun j => (key h.1 j).2 (h.2 j)⟩
    obtain ⟨z, hz, rfl⟩ := im.ge ⟨h.1, h.2.1.trans_lt σ1⟩
    have : z ∈ times V (ball Λ.B1.D ρ) := ⟨hz.1, (ins hz.2).2 (by simpa [LX] using h.2.1)⟩
    exact ⟨z, ⟨this, fun j => (key this j).1 (h.2.2 j)⟩, rfl⟩
  obtain ⟨φ, ψ, ex', -, cψ⟩ := H.surj (im ▸ cη)
  refine ⟨φ, ψ, cψ, fun b hb => ⟨fun j => AlexanderSpanierDeRhamCochain.dlog (r / 2) (b (rt Λ (m + n)) - χ j (rt Λ (m + n))), fun j => ?_, ?_⟩⟩
  · rw [AlexanderSpanierDeRhamCochain.map_dlog]
    exact dlog_cocycle fun x h => by rw [hι x h]; exact (half_lt_self r0).trans_le ((out hb.1 (mem j)).2 (hb.2 j))
  have mp := hb.maps (Z := V) fun x h => hι x (le h)
  have e : ((productMap (.id _ _) (ι.comp b)).comp L).comp Polynomial.CAlgHom = .id _ _ := by rw [AlgHom.comp_assoc, LA, productMap_left]
  simpa [holeSum, AlexanderSpanierDeRhamCochain.map_map, e, AlexanderSpanierDeRhamCochain.map_dlog, LX, LC] using (ex.map (proper_sec (productMap_left _ _) (fun _ h => h.1.1) mp)).add
    (ex'.map (proper_sec e (fun _ h => h.1) fun x h => im.le ⟨_, mp h, rfl⟩))

end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
