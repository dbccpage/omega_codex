import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Nilpotence
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.Bruhat
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable {𝔅 : FarguesFontaineRing Λ} {Z U : Set (Pt p R)} {k : ℤ} {ω : AlexanderSpanierDeRhamCochain p R}

namespace Cell.IsCellOnStratum
variable [Fintype I] {C : Cell F R I} (h : C.IsCellOnStratum 𝔅 Z)
include h

theorem slice (y) : C.IsCellOnStratum 𝔅 (above C.c Z {y}) := by
  have cl : IsClosed (Pt.comap C.c ⁻¹' {y}) := isClosed_singleton.preimage (Pt.continuous_comap _)
  have st {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ above C.c Z {y}) {P : Prop} (H : .of ψ ∈ Z ∧ C.E Ω φ ψ ∧ P) :
      .of ψ ∈ above C.c Z {y} ∧ C.E Ω φ ψ ∧ P := ⟨⟨H.1, (congrArg Pt.of (C.same H.2.1)).trans m.2⟩, H.2⟩
  exact ⟨h.space.closedIn ⟨_, cl, rfl⟩, fun _ m => h.c_maps m.1, fun i _ m => h.v_maps i m.1, fun φ m => h.c_ne φ m.1,
    h.closed' (fun _ m => m.1.1) fun _ m => m.2.1, fun V s => h.cont V fun _ m => (s m).1, fun φ m a => st m (h.tr φ m.1 a),
    fun φ m u => st m (h.θ φ m.1 u), fun φ ψ m m' => h.inj φ ψ m.1 m'.1, fun φ m v a b => (h.lift φ m.1 v a b).imp fun _ => st m,
    fun V s c M => let ⟨V', a, b, H⟩ := h.bdd V (fun _ m => (s m).1) c M
      ⟨_, Set.inter_subset_inter_left _ a, b.inter_right cl, fun φ ψ v m E le => ⟨H φ ψ v m.1 E le, m.2⟩⟩⟩

theorem fibre (φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω) : (C.fibre φ).IsCellOnStratum 𝔅 (geoFibre C.c Z φ) := by
  have cl : IsClosed {x : Pt p (R ⊗[ℂ_[p]] Ω) | ∀ s, x (C.c s ⊗ₜ 1 - 1 ⊗ₜ φ s) = 0} := by
    rw [Set.setOf_forall]; exact isClosed_iInter fun s => isClosed_eq (Pt.continuous_val _) continuous_const
  have ec {Ω' : Geo p} {ψ : R ⊗[ℂ_[p]] Ω →ₐ[ℂ_[p]] Ω'} (m : .of ψ ∈ geoFibre C.c Z φ) : ψ.comp (C.fibre φ).c = (ψ.comp includeLeft).comp C.c :=
    ((mem_geoFibre ψ).1 m).2.symm
  have st {Ω' : Geo p} {ψ ψ' : R ⊗[ℂ_[p]] Ω →ₐ[ℂ_[p]] Ω'} (m : .of ψ ∈ geoFibre C.c Z φ) {χ} (l : ψ'.comp includeLeft = χ)
      (r : ψ'.comp includeRight = ψ.comp includeRight) {v : I → 𝔅.B Ω'}
      (H : .of χ ∈ Z ∧ C.E Ω' (ψ.comp includeLeft) χ ∧ ∀ i, 𝔅.ent (χ.comp (C.v i)) = v i) :
      .of ψ' ∈ geoFibre C.c Z φ ∧ (C.fibre φ).E Ω' ψ ψ' ∧ ∀ i, 𝔅.ent (ψ'.comp ((C.fibre φ).v i)) = v i := by
    subst l
    refine ⟨?_, ⟨H.2.1, r⟩, H.2.2⟩
    rw [mem_geoFibre] at m ⊢
    rw [r, C.same H.2.1]; exact ⟨⟨H.1, m.1.2⟩, m.2⟩
  refine ⟨(h.space.times fun _ _ => ⟨_, le_rfl, isCompact_singleton, self_mem_nhdsWithin⟩).closedIn ⟨_, cl, rfl⟩, fun x m => ?_,
    fun i _ m => h.v_maps i m.1.1, fun ψ m => ec m ▸ h.c_ne _ m.1.1, ?_, Cont.tensor h.cont fun _ m => m.1.1, fun ψ m a => ?_,
    fun ψ m u => st (ψ' := ψ.comp (onLeft R Ω (C.θ u))) m rfl (congrArg ψ.comp (onLeft_right (C.θ u))) (h.θ (ψ.comp includeLeft) m.1.1 u),
    fun ψ ψ' m m' E e => Algebra.TensorProduct.ext (h.inj _ _ m.1.1 m'.1.1 E.1 e) E.2.symm, fun ψ m v a b => ?_, fun V sub c M => ?_⟩
  · obtain ⟨Ω', ψ, rfl⟩ := x.exists_geo
    rw [Pt.comap_of, ec m]; exact h.c_maps m.1.1
  · refine (h.closed' (D := times (geoFibre C.c Z φ) (geoFibre C.c Z φ)) (f := includeLeft.comp includeLeft) (g := includeRight.comp includeLeft)
      (fun _ m => m.1.1.1) fun _ m => m.2.1.1).and ?_
    simp only [AlgHom.ext_iff, AlgHom.comp_apply]
    exact .all fun _ => .eq _ _
  · rw [ec m]; exact st (ψ' := ψ.comp (onLeft R Ω (C.tr a))) m rfl (congrArg ψ.comp (onLeft_right (C.tr a))) (h.tr (ψ.comp includeLeft) m.1.1 a)
  · rw [ec m] at b
    obtain ⟨χ, H⟩ := h.lift (ψ.comp includeLeft) m.1.1 v a b
    exact ⟨productMap χ (ψ.comp includeRight), st m (Algebra.TensorProduct.productMap_left _ _) (Algebra.TensorProduct.productMap_right _ _) H⟩
  · obtain ⟨V', a, b, H⟩ := h.bdd _ (Set.image_subset_iff.2 fun _ m => (sub m).1.1) (c.image (Pt.continuous_comap _)) M
    exact ⟨geoFibre C.c V' φ, fun _ m => ⟨⟨a m.1.1, m.1.2⟩, m.2⟩, (compact_times b isCompact_singleton).inter_right cl,
      fun ψ ψ' v m E le => ⟨⟨H (ψ.comp includeLeft) (ψ'.comp includeLeft) ⟨_, v, rfl⟩ m.1.1 E.1 (ec m ▸ le), m.1.2⟩, m.2⟩⟩

set_option maxHeartbeats 400000 in
theorem kill_fibre (u : Kˣ) {n : ℕ} (lt : k < n) {y} (hω : deRhamComplex.Closed (above C.c Z {y}) k ω) :
    ∃ a, aug a = 1 ∧ deRhamComplex.Exact (above C.c Z {y}) k (C.mean a ((C.op u ^ n) ω)) := by
  obtain ⟨Ω, φ, rfl, inj⟩ := exists_geoFibre C.c (h.slice y).space (y := y) fun _ m => m.2
  have h' := h.slice (.of φ)
  have H := h'.fibre φ
  generalize above C.c Z {.of φ} = Z' at *
  have pr : IsProper includeLeft (geoFibre C.c Z' φ) Z' := ⟨fun _ m => m.1.1, fun V sub c => by
    convert (compact_times c (isCompact_singleton (x := .of (.id ℂ_[p] Ω)))).inter_right
      (isClosed_iInter fun s => isClosed_eq (Pt.continuous_val (C.c s ⊗ₜ 1 - 1 ⊗ₜ φ s)) (continuous_const (y := 0))) using 1
    exact Set.ext fun _ => ⟨fun m => ⟨⟨m.2, m.1.1.2⟩, Set.mem_iInter.2 m.1.2⟩, fun m => ⟨⟨⟨sub m.1.1, m.1.2⟩, (Set.mem_iInter.1 m.2 :)⟩, m.1.1⟩⟩⟩
  have cl a := Keeps.closed (mul_mem (h'.keeps_mean a) (pow_mem (h'.keeps_op (u := u)) n)) hω
  rcases (geoFibre C.c Z' φ).eq_empty_or_nonempty with e | ⟨x, m⟩
  · exact ⟨1, map_one _, inj _ _ (cl 1) ⟨((cl 1).map pr).deg, 0, Cx.Closed.zero.1, by simp [e, Cx.NullOn]⟩⟩
  have e : x.comap (C.fibre φ).c = .of φ := congrArg (Pt.comap φ) (Set.mem_singleton_iff.1 m.1.2)
  have sp : .of φ ∈ spec _ := e ▸ H.c_maps m
  obtain ⟨D, b, P⟩ := exists_path 𝔅 H.space (ι := includeRight) (fun _ m => DFunLike.congr_fun (Set.mem_singleton_iff.1 m.1.2)) sp (by
    obtain ⟨Ω', ψ, rfl⟩ := x.exists_geo
    obtain ⟨f, -, hf⟩ := 𝔅.cont _ Empty Unit Empty.elim (fun _ => .id _ _) (.X (.inr ())) (spec _) nofun fun _ _ => id
    have := (hf _ (ψ.comp (C.fibre φ).c) (H.c_maps m)).symm.trans ((congrArg f e).trans (hf _ φ sp))
    exact fun z => H.c_ne ψ m (by simpa [z] using this)) u
  have fx (g : R →ₐ[ℂ_[p]] R) κ : AlexanderSpanierDeRhamCochain.map (onLeft R Ω g) (AlexanderSpanierDeRhamCochain.map includeRight κ) = AlexanderSpanierDeRhamCochain.map includeRight κ := by rw [AlexanderSpanierDeRhamCochain.map_map, onLeft_right]
  have sw (g : R →ₐ[ℂ_[p]] R) κ : AlexanderSpanierDeRhamCochain.map includeLeft (AlexanderSpanierDeRhamCochain.map g κ) = AlexanderSpanierDeRhamCochain.map (onLeft R Ω g) (AlexanderSpanierDeRhamCochain.map includeLeft κ) := by
    rw [AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map]; rfl
  obtain ⟨a, a1, a2⟩ := H.nilpotent P (Set.forall_mem_range.2 fun κ => ⟨fx _ κ, fun _ => fx _ κ⟩) lt (hω.map pr)
  have s1 a κ : AlexanderSpanierDeRhamCochain.map includeLeft (C.mean a κ) = (C.fibre φ).mean a (AlexanderSpanierDeRhamCochain.map includeLeft κ) := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b x y => simp only [map_add, LinearMap.add_apply, x, y]
    | single a c => simp only [mean_single, LinearMap.smul_apply, pull_apply, map_smul, sw]; rfl
  have s2 : Function.Semiconj (AlexanderSpanierDeRhamCochain.map includeLeft) (C.op u) ((C.fibre φ).op u) := fun κ => by rw [op_apply, op_apply, map_sub, map_smul, sw]; rfl
  refine ⟨a, a1, inj _ _ (cl a) ?_⟩
  rwa [s1, Module.End.pow_apply, s2.iterate_right, ← Module.End.pow_apply]

theorem kill (u : Kˣ) {n : ℕ} (lt : k < n) (hω : deRhamComplex.Closed Z k ω) (L : Subalgebra ℂ_[p] (Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R) × Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)))
    (h1 : ∀ a, (pull (C.tr a), 1) ∈ L) (h2 : (pull (C.θ u), pull (C.θ u)) ∈ L) : ∃ E, (E, (C.op u ^ n) ^ n) ∈ L ∧ deRhamComplex.Exact Z k (E ω) := by
  classical
  let T (s : Finset {a : AddMonoidAlgebra ℂ_[p] (I → K) // aug a = 1}) := C.mean (∏ a ∈ s, a.1) * C.op u ^ n
  have kp {Z} (h : C.IsCellOnStratum 𝔅 Z) s : Keeps Z (T s) := mul_mem (h.keeps_mean _) (pow_mem h.keeps_op n)
  obtain ⟨l, len, ex⟩ := SoftComplexes.exact_foldr isSoft_deRham h.space (Pt.continuous_comap C.c) (T := fun s => (T s).toAddMonoidHom)
    (fun s => ⟨fun c => by simpa using (kp h s).chain c, fun _ => (kp (h.slice _) s).null, fun _ _ _ => by simp [(kp h s).d]⟩)
    (fun y j c _ _ s t le e => by
      simpa only [T, LinearMap.toAddMonoidHom_coe, ← Finset.prod_sdiff le, map_mul, Module.End.mul_apply, above] using
        Keeps.exact ((h.slice y).keeps_mean (∏ a ∈ t \ s, a.1)) e)
    (fun y j le c _ cl => let ⟨a, a1, a2⟩ := h.kill_fibre u (le.trans_lt lt) cl; ⟨{⟨a, a1⟩}, by simpa [T, above] using a2⟩) lt hω
  have m a : (C.mean a, aug a • 1) ∈ L := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp [Prod.mk_zero_zero]
    | add a b x y => rw [map_add, map_add, add_smul]; exact L.add_mem x y
    | single a c => rw [mean_single, aug_single]; exact L.smul_mem (h1 a) c
  have o : (C.op u, C.op u) ∈ L := L.sub_mem (L.smul_mem h2 _) L.one_mem
  have t s : (T s, C.op u ^ n) ∈ L := by
    have := m (∏ a ∈ s, a.1)
    rw [map_prod aug, Finset.prod_eq_one (M := ℂ_[p]) fun a _ => Subtype.prop a, one_smul] at this
    simpa using L.mul_mem this (L.pow_mem o n)
  obtain ⟨E, a, b⟩ : ∃ E, (E, (C.op u ^ n) ^ l.length) ∈ L ∧ l.foldr (fun s => (T s).toAddMonoidHom) ω = E ω :=
    l.rec ⟨1, L.one_mem, rfl⟩ fun s _ ⟨E, a, b⟩ => ⟨T s * E, by rw [List.length_cons, pow_succ']; exact L.mul_mem (t s) a, congrArg (T s) b⟩
  exact ⟨E, by rwa [len] at a, b ▸ ex⟩

end Cell.IsCellOnStratum

variable (act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R)

variable (Z) in
def Stable : Prop := ∀ g ∈ ClassicalResults.PS.BorelSubgroup N K, ∀ h ∈ ClassicalResults.PS.BorelSubgroup N K, IsProper (act g h) Z Z

variable (Z k) in
def diffs : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p R) := .span _ {φ | ∃ g h ψ, (Multivectors.Upper g 1 ∧ Multivectors.Upper h 1 ∧ deRhamComplex.Closed Z k ψ) ∧ AlexanderSpanierDeRhamCochain.map (act g h) ψ - ψ = φ}

def lifts : Subalgebra ℂ_[p] (Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R) × Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)) where
  carrier := {x | ∀ Z, Stable Z act → x.1 ∈ keeps Z ∧ (∀ k, ∀ φ ∈ diffs Z k act, x.2 φ ∈ diffs Z k act) ∧
    ∀ k φ, deRhamComplex.Closed Z k φ → x.1 φ - x.2 φ ∈ diffs Z k act}
  algebraMap_mem' c Z _ := ⟨(keeps Z).algebraMap_mem c, fun _ _ => Submodule.smul_mem _ c, by simp⟩
  add_mem' a b Z s := ⟨add_mem (a Z s).1 (b Z s).1, fun k φ m => add_mem ((a Z s).2.1 k φ m) ((b Z s).2.1 k φ m), fun k φ c =>
    Set.mem_of_eq_of_mem (add_sub_add_comm _ _ _ _) (add_mem ((a Z s).2.2 k φ c) ((b Z s).2.2 k φ c))⟩
  mul_mem' a b Z s := ⟨mul_mem (a Z s).1 (b Z s).1, fun k φ m => (a Z s).2.1 k _ ((b Z s).2.1 k φ m), fun k φ c => by
    simpa using add_mem ((a Z s).2.2 k _ (Keeps.closed (b Z s).1 c)) ((a Z s).2.1 k _ ((b Z s).2.2 k φ c))⟩

variable (Z k) in
def Kills (Δ : Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)) : Prop := ∀ φ, deRhamComplex.Closed Z k φ → ∃ E, (E, Δ) ∈ lifts act ∧ deRhamComplex.Exact Z k (E φ)

variable {act} {pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R} {Δ : Module.End ℂ_[p] (AlexanderSpanierDeRhamCochain p R)} {A : Set (Pt p R)}

theorem isClosed_van (P) : IsClosed (Pt.comap pr ⁻¹' Van F P) := by
  simp only [Van, Set.setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const).preimage (Pt.continuous_comap _)

namespace IsStrat
open ClassicalResults.PS (BorelSubgroup mul_diag)
variable (St : IsStrat 𝔅 act pr Z) {g h : GL (Fin N) K}
include St

theorem stable (m : ∀ g ∈ BorelSubgroup N K, ∀ h ∈ BorelSubgroup N K, Set.MapsTo (Pt.comap (act g h)) U U) : Stable U act := fun g a h b =>
  proper_section (g := act g⁻¹ h⁻¹) (by simp [St.comp, St.one]) (m g a h b) (m _ (inv_mem a) _ (inv_mem b))

theorem stable_van (P : Fin N → Fin N → Prop) (hP : ∀ r s r' s', r ≤ r' → s' ≤ s → P r s → P r' s') : Stable (above pr Z (Van F P)) act :=
  St.stable fun g a h b => St.maps P hP g h a b

theorem stable_self : Stable Z act := by simpa [Van, above] using St.stable_van (fun _ _ => False) (by simp)

theorem stable_diff (s : Stable U act) (t : Stable (U ∩ A) act) : Stable (U \ A) act := St.stable fun g a h b x m =>
  ⟨(s g a h b).maps m.1, fun n => m.2 (by
    simpa [Pt.comap_comap, St.comp, St.one] using ((t _ (inv_mem a) _ (inv_mem b)).maps ⟨(s g a h b).maps m.1, n⟩).2)⟩

theorem mem_lifts (a : g ∈ BorelSubgroup N K) (b : h ∈ BorelSubgroup N K) : (pull (act g h), pull (act g h)) ∈ lifts act := fun U s => by
  have nm {g u : GL (Fin N) K} (a : g ∈ BorelSubgroup N K) (c : Multivectors.Upper u 1) : Multivectors.Upper (g * u * g⁻¹) 1 :=
    have b : u ∈ BorelSubgroup N K := c.1
    ⟨mul_mem (mul_mem a b) (inv_mem a), fun k => by
      rw [mul_diag (mul_mem a b) (inv_mem a), mul_diag a b, mul_right_comm, ← mul_diag a (inv_mem a)]; simp [c.2]⟩
  refine ⟨keeps_pull (s g a h b), fun k => (Submodule.span_le (p := (diffs U k act).comap (pull (act g h)))).2 ?_, by simp⟩
  rintro _ ⟨u, v, ψ, c, rfl⟩
  exact Submodule.subset_span ⟨_, _, _, ⟨nm (inv_mem a) c.1, nm b c.2.1, c.2.2.map (s g a h b)⟩, by simp [AlexanderSpanierDeRhamCochain.map_map, St.comp, mul_assoc]⟩

theorem ker (sp : IsSpace U) (cl : IsClosed A) (s : Stable U act) (t : Stable (U ∩ A) act) (kill : Kills (U \ A) k act Δ)
    (c : deRhamComplex.Closed U k ω) (e : deRhamComplex.Exact (U ∩ A) k ω) : ∃ E, (E, Δ) ∈ lifts act ∧ deRhamComplex.Exact U k (E ω) := by
  have op : OpenIn (U \ A) U := ⟨_, cl.isOpen_compl, rfl⟩
  obtain ⟨a, a1, a2⟩ := e.2
  obtain ⟨b, b1, b2⟩ := isSoft_deRham.exists_lift sp ⟨A, cl, rfl⟩ a1
  have ex : deRhamComplex.Exact U k (deRhamComplex.d b) := ⟨by simpa using isSoft_deRham.d_deg _ _ b1.deg, b, b1, by simp [Cx.NullOn]⟩
  have c := c.sub (isSoft_deRham.closed ex)
  have n : deRhamComplex.NullOn (U ∩ A) (ω - deRhamComplex.d b) := fun x m => by simpa using add_mem (a2 x m) (isSoft_deRham.d_null _ _ (b2 x m))
  obtain ⟨E, l, e⟩ := kill _ ⟨isSoft_deRham.chain_open op c.1 (by simpa using n), fun x m => c.2 x m.1⟩
  exact ⟨E, l, by simpa using (isSoft_deRham.exact_extend op e (by simpa using Keeps.null (l _ t).1 n)).add (Keeps.exact (l _ s).1 ex)⟩

theorem coker (sp : IsSpace U) (cl : IsClosed A) (s : Stable U act) (t : Stable (U ∩ A) act) (kill : Kills (U \ A) (k + 1) act Δ)
    (c : deRhamComplex.Closed (U ∩ A) k ω) : ∃ E ψ, (E, Δ) ∈ lifts act ∧ deRhamComplex.Closed U k ψ ∧ deRhamComplex.Exact (U ∩ A) k (ψ - E ω) := by
  have op : OpenIn (U \ A) U := ⟨_, cl.isOpen_compl, rfl⟩
  obtain ⟨b, b1, b2⟩ := isSoft_deRham.exists_lift sp ⟨A, cl, rfl⟩ c.1
  have db : deRhamComplex.Closed U (k + 1) (deRhamComplex.d b) := isSoft_deRham.closed ⟨isSoft_deRham.d_deg _ _ b1.deg, b, by simpa, by simp [Cx.NullOn]⟩
  have n : deRhamComplex.NullOn (U ∩ A) (deRhamComplex.d b) := fun x m => by simpa using sub_mem (c.2 x m) (isSoft_deRham.d_null _ _ (b2 x m))
  obtain ⟨E, l, -, a, a1, a2⟩ := kill _ ⟨isSoft_deRham.chain_open op db.1 (by simpa using n), fun x m => db.2 x m.1⟩
  rw [add_sub_cancel_right] at a1
  obtain ⟨e, e1, e2, e3⟩ := isSoft_deRham.exists_extend op a1
  rw [sdiff_sdiff_right_self] at e3
  have kU : Keeps U E := (l _ s).1
  have kA : Keeps (U ∩ A) E := (l _ t).1
  have ch : deRhamComplex.Chain U k (E b - e) := SoftComplexes.chain_sub (kU.chain b1) ⟨e1.deg,
    fun x m => (em (x ∈ A)).elim (fun n => isSoft_deRham.le x (e3 x ⟨m, n⟩)) fun n => e1.reg x ⟨m, n⟩, e1.supp.imp fun V h => ⟨fun _ m => (h.1 m).1, h.2.1,
      fun x m => (em (x ∈ A)).elim (fun n => e3 x ⟨m.1, n⟩) fun n => h.2.2 x ⟨⟨m.1, n⟩, m.2⟩⟩⟩
  refine ⟨E, _, l, ⟨ch, fun x m => ?_⟩, sub_mem ch.deg (kA.closed c).deg, 0, Cx.Closed.zero.1, fun x m => ?_⟩
  · rw [map_sub, kU.d]
    by_cases o : x ∈ A
    · exact sub_mem (kA.null n x ⟨m, o⟩) (isSoft_deRham.d_null _ _ (e3 x ⟨m, o⟩))
    · simpa using add_mem (a2 x ⟨m, o⟩) (isSoft_deRham.d_null _ _ (e2 x ⟨m, o⟩))
  · simpa [sub_right_comm _ e] using sub_mem (neg_mem (kA.null b2 x m)) (e3 x m)

end IsStrat

variable (𝔅) in
theorem exists_kills (u : Fin N → Fin N → Kˣ) (n : ℕ) : ∃ L : List (Fin N × Fin N × ℤ), (∀ x ∈ L, x.1 ≠ x.2.1) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] act pr (Z : Set (Pt p R)), IsStrat 𝔅 act pr Z → ∀ k < (n : ℤ),
      Kills (Z \ Pt.comap pr ⁻¹' Van F fun r s => s < r) k act (delta (fun g h => pull (act g h)) u L) := by
  let G (P : Fin N → Fin N → Prop) := ∃ L : List (Fin N × Fin N × ℤ), (∀ x ∈ L, x.1 ≠ x.2.1) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] act pr (Z : Set (Pt p R)), IsStrat 𝔅 act pr Z → ∀ k < (n : ℤ),
      Kills (Z \ Pt.comap pr ⁻¹' Van F P) k act (delta (fun g h => pull (act g h)) u L)
  have step (i j : Fin N) (lt : j < i) : G (fun r s => s < r ∧ (s < j ∨ s = j ∧ i < r)) → G fun r s => s < r ∧ (s < j ∨ s = j ∧ i ≤ r) := by
    rintro ⟨L, ne, H⟩
    refine ⟨L ++ .replicate (n * n) (i, j, ∑ x : {r // r < i} ⊕ {s // j < s}, bif x.isRight then 1 else -1),
      List.forall_mem_append.2 ⟨ne, fun x m => by rw [List.eq_of_mem_replicate m]; exact lt.ne'⟩, fun R _ _ act pr Z St k hk φ c => ?_⟩
    obtain ⟨C, on, sg, θ, tr⟩ := St.cell i j lt
    have H := H R act pr Z St k hk
    have s := St.stable_diff St.stable_self (St.stable_van (fun r s => s < r ∧ (s < j ∨ s = j ∧ i ≤ r)) (by omega))
    have t := St.stable_van (fun r s => s < r ∧ (s < j ∨ s = j ∧ i < r)) (by omega)
    have e : Van F (fun r s => s < r ∧ (s < j ∨ s = j ∧ i ≤ r)) = Van F (fun r s => s < r ∧ (s < j ∨ s = j ∧ i < r)) ∩ Van F fun r s => r = i ∧ s = j :=
      Set.ext fun _ => (forall_congr' fun _ => (imp_congr_left (by dsimp only; omega)).trans or_imp).trans forall_and
    set U := Z \ Pt.comap pr ⁻¹' Van F fun r s => s < r ∧ (s < j ∨ s = j ∧ i ≤ r)
    set A := Pt.comap pr ⁻¹' Van F fun r s => s < r ∧ (s < j ∨ s = j ∧ i < r)
    rw [show above pr Z (Str F i j) = U ∩ A by ext; simp [U, A, Str, above, e]; tauto] at on
    rw [show Z \ A = U \ A by ext; simp [U, A, e]; tauto] at H
    obtain ⟨E, l, ex⟩ := on.kill (u i j) hk (c.restrict ⟨A, isClosed_van _, rfl⟩) (lifts act) (fun a V s => by
        obtain ⟨g, h, x, y, e⟩ := tr a
        rw [e]
        exact ⟨keeps_pull (s g x.1 h y.1), fun _ _ => id, fun k ψ c => Submodule.subset_span ⟨g, h, ψ, ⟨x, y, c⟩, rfl⟩⟩)
      (θ _ ▸ St.mem_lifts (Matrix.blockTriangular_diagonal _) (Matrix.blockTriangular_diagonal _))
    obtain ⟨E', l', ex⟩ := St.ker (U := U) (A := A) (St.space.openIn ⟨_, (isClosed_van _).isOpen_compl, rfl⟩) (isClosed_van _) s
      (St.stable fun g a h b x m => ⟨(s g a h b).maps m.1, ((t g a h b).maps ⟨m.1.1, m.2⟩).2⟩) H (Keeps.closed (l _ s).1 c) ex
    refine ⟨E' * E, ?_, ex⟩
    rw [Cell.op, θ, sg, ← pow_mul] at l
    rw [delta, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    exact (lifts act).mul_mem l' l
  have zero : G fun _ _ => False := ⟨[], by simp, fun R _ _ act pr Z _ k _ φ c =>
    ⟨1, (lifts act).one_mem, c.deg, 0, Cx.Closed.zero.1, by simp [Van, Cx.NullOn]⟩⟩
  change G fun r s => s < r
  clear_value G
  have cg {P Q} (h : G P) (e : ∀ r s, P r s ↔ Q r s) : G Q := (funext₂ fun r s => propext (e r s) : P = Q) ▸ h
  suffices ∀ j : ℕ, G fun r s => s < r ∧ s < j from cg (this N) (by omega)
  intro j
  induction j with
  | zero => exact cg zero (by simp)
  | succ j ih =>
  suffices ∀ m : ℕ, G fun r s => s < r ∧ (s < j ∨ s = j ∧ N ≤ r + m) from cg (this N) (by omega)
  intro m
  induction m with
  | zero => exact cg ih (by omega)
  | succ m ih =>
  by_cases c : j < N - 1 - m
  · exact cg (step ⟨N - 1 - m, by omega⟩ ⟨j, by omega⟩ c (cg ih (by grind))) (by grind)
  · exact cg ih (by omega)
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
