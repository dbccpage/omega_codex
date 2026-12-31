import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.SolenoidTrace
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.Lift
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.ParabolicFibresLattices
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.CoefficientSystems
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
open Blk (pm)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (b : Bool) (S : Set (Pl K))

variable (n) in
abbrev scL := (ZetaPairing.scal n X S).prod (ZetaPairing.scal 1 X S) (leviAct X) fun _ _ => rfl

variable (n) in
def scP : Scal (par (endSub n K b)) (AdelicParabolicSubgroup n X b) (X.latAct.comp (par (endSub n K b)).subtype) X.good where
  emb := ep X b
  rt := (pp S).comp (ep X b)
  U := (cong p K _).subgroupOf _
  V := (ZetaPairing.scal (n + 1) X S).V.subgroupOf _
  lat x := (ZetaPairing.scal (n + 1) X S).lat x.1
  isOpen := (isOpen_cong (p := p) (K := K) (N := n + 1)).preimage continuous_subtype_val
  isCompact := isCompact_adelicParabolic_preimage (isCompact_cong (p := p))
  le _ h := (ZetaPairing.scal (n + 1) X S).le h
  comm γ v h := Subtype.ext ((ZetaPairing.scal (n + 1) X S).comm γ.1 v.1 h)
  lat_eq x y := (ZetaPairing.scal (n + 1) X S).lat_eq x.1 y.1
  lat_mul γ x := (ZetaPairing.scal (n + 1) X S).lat_mul γ.1 x.1
  lat_good x := (ZetaPairing.scal (n + 1) X S).lat_good x.1
  cocompact := by
    obtain ⟨C, c, k⟩ := (Sol.isProperLabelling_parabolic (n := n) X b 1).cocpt
    refine ⟨_, (c.image continuous_swap).image (continuous_parabolicCell₂ X b), fun x => ?_⟩
    obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq₂ x
    exact (k (m, w)).imp fun γ h => ⟨(Sol.onRad b γ w, Sol.onLevi X (Sol.toLevi b γ) m), ⟨_, h, rfl⟩, Subtype.ext (Sol.cell_act X b γ w m)⟩

def parabolicLattice₃ (j : SubspaceFlagVertex K (n + 1)) (x : AdelicParabolicSubgroup n X b) := (ZetaPairing.scal (n + 1) X S).ℓ j.g x.1
def fr (j : SubspaceFlagVertex K (n + 1)) : par (endSub n K b) := ⟨_, toPar_mem _ j.g⟩

variable {b} {Ψ : ParabolicCoefficientSystem n K R b W} (v : Ψ.Valid) (act : Ψ.act = (·.1 • ·))

theorem zetaLattice_eq_parabolicLattice₂ {x : AdelicParabolicSubgroup n X b} {a Y} (h : idem S • Y = idem S • x.1⁻¹.val) (k : x.1⁻¹ * a ∈ Zeta.lat p _ S) (j) :
    X.zetaLattice S (cong p K _) j (a, Y) = parabolicLattice₃ X b S j x := by
  rw [Tr.Rel.zetaLattice_eq_smul X (g := x.1⁻¹) h]
  refine ((leftCoset_eq_iff (cong p K _) (x := x.1 * part S (X.emb j.g))).2 ?_).symm
  convert Md.mem_lat.1 k using 1
  exact ga_ext fun v => by by_cases m : v ∈ S <;> simp [m, mul_assoc, -evalGL_emb]

include v act in
theorem framed : Scal.Framed Ψ .univ (fr b) := ⟨v, fun γ j _ => ⟨trivial, by rw [act]; exact Subtype.ext (toPar_mul γ.2 j.g)⟩, by simp⟩

include v act in
theorem isPull_parabolicScalarSystem : (parFib n K b).IsPull (X.latAct.comp (par _).subtype) X.good (Scal.base Ψ .univ) ((scP n X b S).sys (parFib n K b) Ψ)
    (fun γ => (scP n X b S).mv γ) (fun a _ => a) (parabolicLattice₃ X b S) := by
  refine isPull_of _ (Sol.isFund_par X b).valid (framed v act) (fun _ _ => (ZetaPairing.scal _ X S).lat_good _) (fun j y γ => ?_) (fun j y => ?_)
    fun u h j y => (ZetaPairing.scal _ X S).ℓ_inv j.g y.1 h
  · rw [parabolicLattice₃, parabolicLattice₃, MonoidHom.comp_apply, ← Scal.ℓ_mul, show (Ψ.act γ.2 j).g = γ.2.1 * j.g by rw [act]; rfl]
    exact congrArg (ZetaPairing.scal _ X S).lat (by simp [scP, ZetaPairing.scal, mul_assoc])
  · obtain ⟨o, c⟩ := (ZetaPairing.scal _ X S).fibre_ℓ j.g (parabolicLattice₃ X b S j y)
    exact ⟨o.2.preimage continuous_subtype_val, isCompact_adelicParabolic_preimage c⟩

variable {X} {T : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) → LeviMatrix₅ n K → Set (Fin n → Af K) → R} (hT : IsRadTrace X b T)

theorem isSchwartz_of_mem_sub₂ {S r ψ} (h : ψ ∈ ((scP n X b S).sys (parFib n K b) Ψ).sub r) : IsSch .univ ψ :=
  have k := ((Scal.mem_sub _).1 h).1
  ⟨k.1, k.2.1, Set.subset_univ _⟩

include hT
theorem sol_zero (s) : sol X b T s 0 = 0 := funext fun _ => integ_zero (tau_dist hT _ _).empty

include act in
theorem isCocycle_sol (nil : IsNilpotent (p : R)) (le : wild p K ⊆ S) :
    ((scP n X b S).sys (parFib n K b) Ψ).IsCocycle (((scL n X S).comap (ql b)).sys (leviFib n K) Ψ) (Prod.map (ql b) id) (Prod.map (leviFramedVertex b) id)
      (2 * (deg K * n)) fun r => sol X b T ((r.map pairUp).map Vx.g) := by
  have M := (Sol.retr_leviFx (n := n) (K := K) b).mor
  have nz {s ψ} (h : sol X b T s ψ ≠ 0) : ψ ≠ 0 := fun e => h (e ▸ sol_zero hT s)
  have ne {s t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))} {g} (l : t ⊆ s) (e : t.length = g + 1) : s.map Prod.fst ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem (l (List.head_mem (List.ne_nil_of_length_eq_add_one e))))
  have e (s : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))) : (s.map (Prod.map (leviFramedVertex b) id)).map Prod.fst = (s.map Prod.fst).map (leviFramedVertex b) := by simp
  refine ⟨⟨fun γ i => Prod.ext (M.act γ.1 i.1) rfl, fun t _ => ⟨fun x h y k => funext fun m =>
      integ_add (tau_dist hT _ _) (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ h) m) (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ k) m),
      fun r x h => funext fun m => integ_smul (tau_dist hT _ _) (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ h) m) r⟩,
    fun γ t _ ψ h => funext fun m => .trans ?_ (sol_eqv hT le (isSchwartz_of_mem_sub₂ h) γ.1 γ.2 m), fun s t l k ψ h => ?_, fun s t l k ψ h z => ?_⟩, fun s t _ _ ψ h => ?_⟩
  · refine congrArg (sol X b T · _ m) ?_
    simp only [List.map_map]
    exact List.map_congr_left fun i _ => Prod.ext rfl (congrArg Vx.g (congr_fun₂ act γ.2 i.2))
  · have c := isSchwartz_solenoid (s := (t.map pairUp).map Vx.g) hT nil (isSchwartz_of_mem_sub₂ h)
    refine (Scal.mem_sub _).2 ⟨⟨c.1, c.2, ?_⟩, fun o => e s ▸ M.ok _ (ne l k) (((Scal.mem_sub _).1 h).2 (nz o))⟩
    rintro x ⟨⟨u, hu, a⟩, u', hu', c⟩ m
    obtain rfl : pm Sᶜ (u, u') = x := Prod.ext a c
    have (w : Fin n → Af K) := ((Scal.mem_sub _).1 h).1.2.2 (pc X b 0 (pm Sᶜ (u, u')))
      ⟨_, Md.levi_mem_cong (m := (u, u')) ⟨hu, hu'⟩, (Blk.part_levi_eq_levi_partPair ..).trans Md.cell_zero.symm⟩ (pc X b w m)
    simp only [parabolicCell_mul₂, mulVec_zero, add_zero] at this
    simp only [sol, this]
    exact integ_congr (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ h) m) fun U t _ => tau_wild hT t (by simp [Blk.partPair_apply, part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le])
  · exact (Scal.mem_null _).2 fun o => e s ▸ M.bd _ (ne l k) (((Scal.mem_sub _).1 h).2 (nz o)) ((Scal.mem_null _).1 z (nz o))
  refine (Scal.mem_null _).2 fun o => (o (funext fun m => ?_)).elim
  simp only [List.map_map]
  rw [← ArtinSoluble.Z.K.cob_map _ (sol X b T · ψ), ArtinSoluble.Z.K.cob_apply]
  exact (integ_cob (c := (tau X b T · m)) (fun _ _ => tau_dist hT _ _) (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ h) m)).symm.trans
    (integ_eq_zero (isSchwartz_parabolicCell_slice (isSchwartz_of_mem_sub₂ h) m) fun U t _ => tau_closed hT _ _ t)

theorem exists_period (nil : IsNilpotent (p : R)) {g : ℕ} {t : Fin g → Fin n → K} {V : AddSubgroup (Fin n → Af K)}
    (hV : IsTest .univ (V : Set (Fin n → Af K))) (ht : ∀ i, sg X • (algebraMap K (Af K) ∘ t i) ∈ V) :
    ∃ L : AddSubgroup (Fin n → Af K), IsTest .univ (L : Set (Fin n → Af K)) ∧ (∀ i, algebraMap K (Af K) ∘ t i ∈ L) ∧ ∀ δ m,
      kuhn (fun s => tau X b T (s.map (·, δ)) m L) (fun I => rad b (∑ i ∈ I, t i)) = kuhn (T · 1 V) fun I => (rad b (∑ i ∈ I, t i), 1) := by
  obtain ⟨L, hL⟩ : ∃ L : AddSubgroup (Fin n → Af K), ∀ x, x ∈ L ↔ sg X • x ∈ V := ⟨V.comap (DistribSMul.toAddMonoidHom _ (sg X)), fun _ => .rfl⟩
  have e : (L : Set (Fin n → Af K)) = zt X b 1 ⁻¹' V := by ext; simp [inverseOffDiagonal_apply, hL]
  have l : IsTest .univ (L : Set (Fin n → Af K)) := e ▸ Kron.EulerLocalisation.test_preimage hV _
  simp only [← hL] at ht
  refine ⟨L, l, ht, fun δ m => .trans ?_ ((tau_period hT nil l ht m).trans (by simp [tau, e]))⟩
  have := kuhn_base t (c := fun s : List (_ × _) => tau X b T (s.map fun x => (rad b x.1, x.2)) m L)
    (fun s => (ArtinSoluble.Z.K.cob_map _ (tau X b T · m L) s).symm.trans (tau_closed hT _ _ l)) (fun i s => ?_) δ 1
  · simpa only [Kron.kuhn_map _ _ (tau X b T · m L)] using this
  refine .trans ?_ (tau_left hT ⟨_, rad_mem_par b (t i)⟩ l)
  have : (fun x => algebraMap K (Af K) (t i x)) ∈ L := ht i
  simp [ql, rat_rad, ← rad_add, Function.comp_def, Set.preimage, add_mem_cancel_left (neg_mem this)]

end ArtinAllFields.Bd.LatticeCount₂
