import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Polydisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
noncomputable section
open Filter Topology
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.UnipotentAction
open C.Rec Loc Classical
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) {ι κ X : Type} [Fintype ι] [Fintype κ] [Nonempty X] (D : Disc p ι X) (s : Set ι)

theorem exists_cut (x : X) : ∃ y, D.T y = fun i => if i ∈ s then 𝔈.D.T 0 () else D.T x i :=
  D.surj _ fun i => by split_ifs <;> exact Disc.lt ..

def cut (x : X) : X := (exists_cut 𝔈 D s x).choose

theorem T_cut (x i) : D.T (cut 𝔈 D s x) i = if i ∈ s then 𝔈.D.T 0 () else D.T x i := congrFun (exists_cut 𝔈 D s x).choose_spec i

theorem ev_cut (x i a) : D.T (cut 𝔈 D s x) i a = Hol.ev D x (if i ∈ s then if a = 0 then 1 else 0 else Hol.coord D i a) := by
  rw [T_cut]; split_ifs with h k <;> simp [*, LocalModelAction.T_zero]

theorem mor_cut : D.IsMor D ⊤ (cut 𝔈 D s) := fun i a => by simp only [ev_cut]; exact Hol.mem D _

theorem cut_coord (i a) : Hol.pull D D (cut 𝔈 D s) (Hol.coord D i a) = if i ∈ s then if a = 0 then 1 else 0 else Hol.coord D i a := by
  ext; rw [Hol.ev_pull (mor_cut 𝔈 D s), PerfectoidCovers.ev_coord, ev_cut]

variable {D} in
structure Free (Z : Set (Pt p (Hol D))) (e : κ ↪ ι) : Prop where
  space : IsSpace Z
  le : Z ⊆ spec D
  mem : ∀ j, e j ∈ s
  van : ∀ x ∈ Z, ∀ i ∈ s, i ∉ Set.range e → x (Hol.coord D i 1) = 0
  sat : ∀ {Ω : Geo p} (φ ψ : Hol D →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → .of ψ ∈ spec D →
    (∀ i ∉ Set.range e, ∀ a, ψ (Hol.coord D i a) = φ (Hol.coord D i a)) → .of ψ ∈ Z

def zeros : Set (Pt p (Hol D)) := {x | ∀ i ∈ s, x (Hol.coord D i 1) = 0}

theorem isClosed_zeros : IsClosed (zeros D s) := by
  simp only [zeros, Set.setOf_forall]
  exact isClosed_biInter fun _ _ => isClosed_eq (Pt.continuous_val _) continuous_const

variable {𝔈 D s} {Z : Set (Pt p (Hol D))} {e : κ ↪ ι} {u v : X → κ → 𝔈.X}

theorem coord_zero {Ω : Geo p} {φ : Hol D →ₐ[ℂ_[p]] Ω} {i} (h : Pt.of φ (Hol.coord D i 1) = 0) (a) : φ (Hol.coord D i a) = if a = 0 then 1 else 0 :=
  PerfectoidCovers.chr_eq_zero (t := PerfectoidCovers.chr φ i) (norm_eq_zero.1 h) a

theorem mor_of (hu : ∀ x j, (𝔈.disc κ).T (u x) j = D.T x (e j)) : D.IsMor (𝔈.disc κ) ⊤ u := fun j a => by simp only [hu]; exact Disc.T_mem _ a

theorem Free.isIso (h : Free s Z e) (hu : ∀ x j, (𝔈.disc κ).T (u x) j = D.T x (e j)) :
    IsIso (productMap (Hol.pull D D (cut 𝔈 D s)) (Hol.pull D (𝔈.disc κ) u)) Z (times (Z ∩ zeros D s) (spec _)) := by
  have cf := cut_coord 𝔈 D s
  have cg (j) := PerfectoidCovers.pull_coord (mor_of hu) (hu · j)
  have mf := Hol.mapsTo_pull (mor_cut 𝔈 D s)
  have mg := Hol.mapsTo_pull (mor_of hu)
  generalize Hol.pull D D (cut 𝔈 D s) = f, Hol.pull D (𝔈.disc κ) u = g at *
  have iff {x} (a : x ∈ spec D) (z : x ∈ zeros D (s \ .range e)) : x.comap f ∈ Z ↔ x ∈ Z := by
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    have k (i) (n : i ∉ Set.range e) (a) : φ (f (Hol.coord D i a)) = φ (Hol.coord D i a) := by
      by_cases m : i ∈ s; simp [cf, m, coord_zero (z i ⟨m, n⟩)]; simp [cf, m]
    exact ⟨fun m => h.sat (φ.comp f) φ m a fun i n a => (k i n a).symm, fun m => h.sat φ (φ.comp f) m (mf a) k⟩
  have van : Z ⊆ zeros D (s \ .range e) := fun x m i k => h.van x m i k.1 k.2
  have mem (x : Pt p (Hol D)) (A B) : x.comap (productMap f g) ∈ times A B ↔ x.comap f ∈ A ∧ x.comap g ∈ B := by
    simp only [times, Set.mem_setOf_eq, Pt.comap_comap, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]
  refine IsProper.isIso ⟨fun x m => (mem ..).2 ⟨⟨(iff (h.le m) (van m)).2 m, fun i k => by simp [cf, k]⟩, mg (h.le m)⟩, fun V le c => ?_⟩ fun Ω φ m => ?_
  · rw [show above (productMap f g) Z V = spec D ∩ above (productMap f g) (zeros D (s \ .range e)) V from Set.ext fun x =>
      ⟨fun k => ⟨h.le k.1, van k.1, k.2⟩, fun k => ⟨(iff k.1 k.2.1).1 ((mem ..).1 (le k.2.2)).1.1, k.2.2⟩⟩]
    refine PerfectoidCovers.isCompact_of_bdd ((isClosed_zeros ..).inter (c.isClosed.preimage (Pt.continuous_comap _))) fun i => ?_
    filter_upwards [PerfectoidCovers.eventually_ball (D := D) (V := Pt.comap includeLeft '' V) (by rintro _ ⟨x, k, rfl⟩; exact h.le (le k).1.1) (c.image (Pt.continuous_comap _)),
      PerfectoidCovers.eventually_ball (Set.image_subset_iff.2 fun x k => (le k).2) (c.image (Pt.continuous_comap (includeRight (R := ℂ_[p]) (A := Hol D) (B := Hol (𝔈.disc κ))))), Ioo_mem_nhdsLT one_pos] with ρ a b r x k
    by_cases n : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := n; simpa [cg] using PerfectoidCovers.coord_le (b ⟨_, k.2.2, rfl⟩) j
    by_cases m : i ∈ s
    · exact (k.2.1 i ⟨m, n⟩).trans_le r.1.le
    · simpa [cf, m] using PerfectoidCovers.coord_le (a ⟨_, k.2.2, rfl⟩) i
  obtain ⟨α, β, rfl⟩ : ∃ α β, productMap α β = φ := ⟨φ.comp includeLeft, φ.comp includeRight, by ext <;> simp [← map_mul]⟩
  simp only [times, Set.mem_setOf_eq, Pt.comap_of, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right] at m
  obtain ⟨ψ, ⟨sp, k⟩, -⟩ := existsUnique_point D (Function.extend e (PerfectoidCovers.chr β) (PerfectoidCovers.chr α)) fun i => by
    rw [Function.extend_def]; split_ifs; exacts [PerfectoidCovers.coord_lt_one m.2 _, PerfectoidCovers.coord_lt_one (h.le m.1.1) _]
  have on (j a) : ψ (Hol.coord D (e j) a) = β (Hol.coord _ j a) := by rw [k, e.injective.extend_apply]; rfl
  have off (i) (n : i ∉ Set.range e) (a) : ψ (Hol.coord D i a) = α (Hol.coord _ i a) := by rw [k, Function.extend_apply' _ _ _ n]; rfl
  have l : ψ.comp f = α := PerfectoidCovers.point_ext (mf sp) (h.le m.1.1) fun i a => by
    by_cases q : i ∈ s; simp [cf, q, coord_zero (m.1.2 i q)]; simp [cf, q, off i fun ⟨j, k⟩ => q (k ▸ h.mem j)]
  have r : ψ.comp g = β := PerfectoidCovers.point_ext (mg sp) m.2 (by simp [cg, on])
  refine ⟨ψ, ⟨h.sat α ψ m.1.1 sp off, by ext <;> simp [← l, ← r]⟩, fun χ q => PerfectoidCovers.point_ext (h.le q.1) sp fun i a => ?_⟩
  by_cases n : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := n; simpa [cg, on] using DFunLike.congr_fun q.2 (1 ⊗ₜ Hol.coord _ j a)
  by_cases t : i ∈ s
  · rw [off i n, coord_zero (m.1.2 i t), coord_zero (h.van _ q.1 i t n)]
  · simpa [cf, t, off i n] using DFunLike.congr_fun q.2 (Hol.coord _ i a ⊗ₜ 1)

theorem Free.exact (h : Free s Z e) (hu : ∀ x j, (𝔈.disc κ).T (u x) j = D.T x (e j)) (hv : D.IsMor (𝔈.disc κ) ⊤ v) {A : Hol D →ₐ[ℂ_[p]] Hol D}
    (pr : IsProper A Z Z) (hA : ∀ x, ∃ y, (∀ f, Hol.ev D x (A f) = Hol.ev D y f) ∧ (∀ i ∉ s, D.T y i = D.T x i) ∧ u x + v (cut 𝔈 D s x) = u y)
    {k φ} (c : deRhamComplex.Closed Z k φ) : deRhamComplex.Exact Z k (AlexanderSpanierDeRhamCochain.map A φ - φ) := by
  choose α ev fix tr using hA
  obtain ⟨k, rfl⟩ : ∃ l, l + 2 * (Fintype.card κ : ℤ) = k := ⟨_, sub_add_cancel ..⟩
  have iso := h.isIso hu
  have mu := mor_of hu
  have mc := mor_cut 𝔈 D s
  obtain ⟨ψ, cψ, ex⟩ := (bij_top _ (h.space.closedIn ⟨_, isClosed_zeros D s, rfl⟩) iso k).surj φ c
  obtain ⟨V, le, cV, null⟩ := cψ.supp
  obtain ⟨r₀, h₀, bd⟩ := PerfectoidCovers.exists_rad (PerfectoidCovers.eventually_ball (Set.image_subset_iff.2 fun x m => Hol.mapsTo_pull hv (h.le (le m).1))
    (cV.image (Pt.continuous_comap (Hol.pull D (𝔈.disc κ) v))))
  obtain ⟨r, lt, r1⟩ := exists_between h₀.2
  have hr : r ∈ Set.Ioo 0 1 := ⟨h₀.1.trans lt, r1⟩
  obtain ⟨ρ, hρ, top⟩ := Top.affine D 𝔈 mu (hv.comp mc) (A := 1) (n := 0) (by simp) hr
  have one (x : κ → 𝔈.X) : 𝔈.lin 1 x = x := funext (by simp [Curve.lin, Matrix.one_apply])
  have ma : D.IsMor (𝔈.disc κ) ⊤ fun x => u (α x) := fun j a => by simpa only [ev, hu, PerfectoidCovers.ev_coord] using Hol.mem D (A (Hol.coord D (e j) a))
  simp only [one, Function.comp_apply, tr, mul_zero, zpow_zero, one_smul] at top
  rw [show Hol.pull D _ (fun x => u (α x)) = A.comp (Hol.pull D (𝔈.disc κ) u) by ext; simp [Hol.ev_pull ma, Hol.ev_pull mu, ev],
    show Hol.pull D _ (v ∘ cut 𝔈 D s) = (Hol.pull D D (cut 𝔈 D s)).comp (Hol.pull D (𝔈.disc κ) v) by
      ext; simp [Hol.ev_pull (hv.comp mc), Hol.ev_pull hv, Hol.ev_pull mc]] at top
  have Af : A.comp (Hol.pull D D (cut 𝔈 D s)) = Hol.pull D D (cut 𝔈 D s) := by
    ext f x; simp only [AlgHom.comp_apply, ev, Hol.ev_pull mc]
    rw [show cut 𝔈 D s (α x) = cut 𝔈 D s x from D.inj (funext (by simp +contextual [T_cut, fix]))]
  generalize Hol.pull D D (cut 𝔈 D s) = f, Hol.pull D (𝔈.disc κ) u = g at *
  have pre (A B) : Pt.comap (productMap f g) ⁻¹' times A B = Pt.comap f ⁻¹' A ∩ Pt.comap g ⁻¹' B := by ext; simp [times, Pt.comap_comap]
  have mf : Set.MapsTo (Pt.comap f) Z (Z ∩ zeros D s) := fun x m => ((pre _ _).le (iso.maps m)).1
  have cpt := iso.compact (times V (ball _ ρ)) (fun x m => ⟨le m.1, Set.mem_biUnion hρ m.2⟩) (BerkovichPoints.isCompact_times cV (isCompact_ball _ hρ.2))
  rw [above, pre] at cpt
  have key : deRhamComplex.Exact Z (k + 2 * Fintype.card κ) (AlexanderSpanierDeRhamCochain.map f ψ * (AlexanderSpanierDeRhamCochain.map (A.comp g) (AlexanderSpanierDeRhamCochain.topOf _) - AlexanderSpanierDeRhamCochain.map g (AlexanderSpanierDeRhamCochain.topOf _))) := by
    let U := ⋂ j, {x : Pt p (Hol D) | x (f (Hol.pull D (𝔈.disc κ) v (Hol.coord _ j 1))) < r}
    have sub : Pt.comap f ⁻¹' V ⊆ U := fun x m => Set.mem_iInter.2 fun j => (PerfectoidCovers.coord_le (bd ⟨_, m, rfl⟩) j).trans_lt lt
    have nul (x) (m : x ∈ Z) (n : x ∉ Pt.comap f ⁻¹' V) : AlexanderSpanierDeRhamCochain.map f ψ ∈ deRhamComplex.null x := AlexanderSpanierDeRhamCochain.null_map (null _ ⟨mf m, n⟩)
    replace top := top.map (f := .id _ _) (Z' := Z ∩ U) fun x m => ⟨h.le m.1,
      (mem_ball_iff _ hr).2 ⟨Hol.mapsTo_pull hv (h.le (mf m.1).1), fun j => le_of_lt (Set.mem_iInter.1 m.2 j)⟩⟩
    rw [AlexanderSpanierDeRhamCochain.map_id] at top
    refine isSoft_deRham.exact_extend ⟨U, isOpen_iInter_of_finite fun j => isOpen_lt (Pt.continuous_val _) continuous_const, rfl⟩
      ((top.mul_left (B := Pt.comap f ⁻¹' V) (Cx.Cocycle.map ⟨cψ.deg, cψ.reg, cψ.closed⟩ fun x m => mf m.1) fun x m => nul x m.1.1 m.2).exact ?_)
      fun x m => AlexanderSpanierDeRhamCochain.null_mul (nul x m.1 fun k => m.2 ⟨m.1, sub k⟩) _
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp cpt
    exact ⟨fun m => ⟨⟨m.1, sub m.2.1⟩, m.2.2, m.2.1⟩, fun m => ⟨m.1.1, m.2.2, m.2.1⟩⟩
  have := ((ex.map pr).sub ex).add key
  rw [map_sub, map_mul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, Af, mul_sub] at this
  convert this using 1; abel

theorem cut_cut {t : Set ι} (le : t ⊆ s) (x) : cut 𝔈 D s (cut 𝔈 D t x) = cut 𝔈 D s x :=
  D.inj (funext fun i => by simp +contextual [T_cut, mt (@le i)])

theorem Free.exact' {t : Set ι} (h : Free (t ∪ .range e) Z e) (dj : ∀ j, e j ∉ t) (hu : ∀ x j, (𝔈.disc κ).T (u x) j = D.T x (e j))
    (hv : D.IsMor (𝔈.disc κ) ⊤ v) {A : Hol D →ₐ[ℂ_[p]] Hol D} (pr : IsProper A Z Z)
    (hA : ∀ x, (∀ i ∈ t, D.T x i = 𝔈.D.T 0 ()) → ∃ y, (∀ f, Hol.ev D x (A f) = Hol.ev D y f) ∧ (∀ i ∉ Set.range e, D.T y i = D.T x i) ∧
      u x + v (cut 𝔈 D (t ∪ .range e) x) = u y) {k φ} (c : deRhamComplex.Closed Z k φ) : deRhamComplex.Exact Z k (AlexanderSpanierDeRhamCochain.map A φ - φ) := by
  have mc := mor_cut 𝔈 D t
  have same (x) (m : x ∈ Z) : x.comap (Hol.pull D D (cut 𝔈 D t)) = x := by
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    refine congrArg Pt.of (PerfectoidCovers.point_ext (φ := φ.comp _) (Hol.mapsTo_pull mc (h.le m)) (h.le m) fun i a => ?_)
    by_cases q : i ∈ t; simp [cut_coord, q, coord_zero (h.van _ m i (.inl q) fun ⟨j, k⟩ => dj j (k ▸ q))]; simp [cut_coord, q]
  have prop {A : Hol D →ₐ[ℂ_[p]] Hol D} (k : IsProper A Z Z) : IsProper ((Hol.pull D D (cut 𝔈 D t)).comp A) Z Z :=
    have eq : Z.EqOn (Pt.comap A) (Pt.comap ((Hol.pull D D (cut 𝔈 D t)).comp A)) := fun x m => congrArg (Pt.comap A) (same x m).symm
    ⟨k.maps.congr eq, fun V a b => by rw [above, ← eq.inter_preimage_eq]; exact k.compact V a b⟩
  have uc (x) : u (cut 𝔈 D t x) = u x := (𝔈.disc κ).inj (funext fun j => by rw [hu, hu, T_cut, if_neg (dj j)])
  have tc (x i) (n : i ∉ t ∪ .range e) : D.T (cut 𝔈 D t x) i = D.T x i := by rw [T_cut, if_neg (not_or.1 n).1]
  have a := h.exact hu hv (prop pr) (fun x => (hA (cut 𝔈 D t x) (by simp +contextual [T_cut])).imp fun y k =>
    ⟨fun f => (Hol.ev_pull mc x _).trans (k.1 f), fun i n => (k.2.1 i (not_or.1 n).2).trans (tc x i n),
      by rw [← k.2.2, uc, cut_cut Set.subset_union_left]⟩) c
  have b := h.exact (v := 0) hu (fun j a => Hol.mem D (algebraMap ℂ_[p] _ ((𝔈.disc κ).T 0 j a)))
    (prop (A := .id _ _) ⟨fun _ => id, fun V a b => (congrArg IsCompact (Set.inter_eq_right.2 a)).mpr b⟩)
    (fun x => ⟨_, Hol.ev_pull mc x, tc x, by simp [uc]⟩) (c.map pr)
  simpa only [AlgHom.comp_id, AlexanderSpanierDeRhamCochain.map_map, sub_sub_sub_cancel_left] using a.sub b

end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.UnipotentAction
