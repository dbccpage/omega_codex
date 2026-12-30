import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.SolenoidTracePeriod
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.Lift
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Solenoid.ParabolicLattices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Matrix Ch ArtinAllFields.Cx Lc Topology ArtinAllFields.Bd.LatticeCount₂
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (b : Bool) (S : Set (Pl K))

variable (n n') in
abbrev scL := (ZetaPairing.scal n X S).prod (ZetaPairing.scal n' X S) (leviAct X) fun _ _ => rfl

variable (n n') in
def scP : Scal (par (endSub n n' K b)) (BlockAdelicParabolic n n' X b) (X.latAct.comp (par (endSub n n' K b)).subtype) X.good where
  emb := ep X b
  rt := (pp S).comp (ep X b)
  U := (cong p K _).subgroupOf _
  V := (ZetaPairing.scal (n + n') X S).V.subgroupOf _
  lat x := (ZetaPairing.scal (n + n') X S).lat x.1
  isOpen := (isOpen_cong (p := p) (K := K) (N := n + n')).preimage continuous_subtype_val
  isCompact := isCompact_parabolic_preimage (isCompact_cong (p := p))
  le _ h := (ZetaPairing.scal (n + n') X S).le h
  comm γ v h := Subtype.ext ((ZetaPairing.scal (n + n') X S).comm γ.1 v.1 h)
  lat_eq x y := (ZetaPairing.scal (n + n') X S).lat_eq x.1 y.1
  lat_mul γ x := (ZetaPairing.scal (n + n') X S).lat_mul γ.1 x.1
  lat_good x := (ZetaPairing.scal (n + n') X S).lat_good x.1
  cocompact := by
    obtain ⟨C, c, k⟩ := (Sol.lab_parabolic (n := n) (n' := n') X b 1).cocpt
    refine ⟨_, (c.image continuous_swap).image (continuous_parabolicCell X b), fun x => ?_⟩
    obtain ⟨w, m, rfl⟩ := exists_parabolicCell_eq x
    exact (k (m, w)).imp fun γ h => ⟨(Sol.onRad b γ w, Sol.onLevi X (Sol.toLevi b γ) m), ⟨_, h, rfl⟩, Subtype.ext (Sol.cell_act X b γ w m)⟩

def parabolicLattice₂ (j : SubspaceFlagVertex K (n + n')) (x : BlockAdelicParabolic n n' X b) := (ZetaPairing.scal (n + n') X S).ℓ j.g x.1
def fr (j : SubspaceFlagVertex K (n + n')) : par (endSub n n' K b) := ⟨_, toPar_mem _ j.g⟩

variable {b} {Ψ : ParabolicSystem n n' K R b W} (v : Ψ.Valid) (act : Ψ.act = (·.1 • ·))

theorem zetaLattice_eq_parabolicLattice {x : BlockAdelicParabolic n n' X b} {a Y} (h : idem S • Y = idem S • x.1⁻¹.val) (k : x.1⁻¹ * a ∈ Zeta.lat p _ S) (j) :
    X.zetaLattice S (cong p K _) j (a, Y) = parabolicLattice₂ X b S j x := by
  rw [Tr.Rel.zetaLattice_eq_smul X (g := x.1⁻¹) h]
  refine ((leftCoset_eq_iff (cong p K _) (x := x.1 * part S (X.emb j.g))).2 ?_).symm
  convert Md.mem_lat.1 k using 1
  exact ga_ext fun v => by by_cases m : v ∈ S <;> simp [m, mul_assoc, -evalGL_emb]

include v act in
theorem framed : Scal.Framed Ψ .univ (fr b) := ⟨v, fun γ j _ => ⟨trivial, by rw [act]; exact Subtype.ext (toPar_mul γ.2 j.g)⟩, by simp⟩

include v act in
theorem isPull_parabolicScalars : (parFib n n' K b).IsPull (X.latAct.comp (par _).subtype) X.good (Scal.base Ψ .univ) ((scP n n' X b S).sys (parFib n n' K b) Ψ)
    (fun γ => (scP n n' X b S).mv γ) (fun a _ => a) (parabolicLattice₂ X b S) := by
  refine isPull_of _ (Sol.isFund_par X b).valid (framed v act) (fun _ _ => (ZetaPairing.scal _ X S).lat_good _) (fun j y γ => ?_) (fun j y => ?_)
    fun u h j y => (ZetaPairing.scal _ X S).ℓ_inv j.g y.1 h
  · rw [parabolicLattice₂, parabolicLattice₂, MonoidHom.comp_apply, ← Scal.ℓ_mul, show (Ψ.act γ.2 j).g = γ.2.1 * j.g by rw [act]; rfl]
    exact congrArg (ZetaPairing.scal _ X S).lat (by simp [scP, ZetaPairing.scal, mul_assoc])
  · obtain ⟨o, c⟩ := (ZetaPairing.scal _ X S).fibre_ℓ j.g (parabolicLattice₂ X b S j y)
    exact ⟨o.2.preimage continuous_subtype_val, isCompact_parabolic_preimage c⟩

variable (n n' K) in
def integralAdelicVectors : AddSubgroup (Fin n × Fin n' → Af K) := .pi .univ fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup

theorem isTest_integralAdelicVectors : IsTest .univ (integralAdelicVectors n n' K : Set (Fin n × Fin n' → Af K)) :=
  ⟨isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles, isOpen_set_pi Set.finite_univ fun _ _ => ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂, Set.subset_univ _⟩

theorem mem_integralAdelicVectors_of_isTorus {t} (ht : IsTorus t) (i) : algebraMap K (Af K) ∘ t i ∈ integralAdelicVectors n n' K := fun j _ v => by
  have := v.valuation_le_one (K := K) ⟨_, (ht _).1 (Submodule.subset_span ⟨i, rfl⟩) j⟩
  exact (v.valuedAdicCompletion_eq_valuation' _).trans_le this

variable {X} {T : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n')) → LeviMatrix₃ n n' K → Set (Fin n × Fin n' → Af K) → R} {t₀ : Fin (2 * (deg K * (n * n'))) → Fin n × Fin n' → K} (hT : IsRadTrace X b t₀ T)

theorem isSchwartz_of_mem_sub {S r ψ} (h : ψ ∈ ((scP n n' X b S).sys (parFib n n' K b) Ψ).sub r) : IsSch .univ ψ :=
  have k := ((Scal.mem_sub _).1 h).1
  ⟨k.1, k.2.1, Set.subset_univ _⟩

include hT
theorem sol_zero (s) : sol X b T s 0 = 0 := funext fun _ => integ_zero (tau_dist hT _ _).empty

include act in
theorem isCocycle_sol (nil : IsNilpotent (p : R)) (le : wild p K ⊆ S) :
    ((scP n n' X b S).sys (parFib n n' K b) Ψ).IsCocycle (((scL n n' X S).comap (ql b)).sys (leviFib n n' K) Ψ) (Prod.map (ql b) id) (Prod.map (leviFlagPair b) id)
      (2 * (deg K * (n * n'))) fun r => sol X b T ((r.map pairUp).map Vx.g) := by
  have M := (Sol.retr_leviFx (n := n) (n' := n') (K := K) b).mor
  have nz {s ψ} (h : sol X b T s ψ ≠ 0) : ψ ≠ 0 := fun e => h (e ▸ sol_zero hT s)
  have ne {s t : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))} {g} (l : t ⊆ s) (e : t.length = g + 1) : s.map Prod.fst ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem (l (List.head_mem (List.ne_nil_of_length_eq_add_one e))))
  have e (s : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))) : (s.map (Prod.map (leviFlagPair b) id)).map Prod.fst = (s.map Prod.fst).map (leviFlagPair b) := by simp
  refine ⟨⟨fun γ i => Prod.ext (M.act γ.1 i.1) rfl, fun t _ => ⟨fun x h y k => funext fun m =>
      integ_add (tau_dist hT _ _) (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub h) m) (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub k) m),
      fun r x h => funext fun m => integ_smul (tau_dist hT _ _) (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub h) m) r⟩,
    fun γ t _ ψ h => funext fun m => .trans ?_ (sol_eqv hT le (isSchwartz_of_mem_sub h) γ.1 γ.2 m), fun s t l k ψ h => ?_, fun s t l k ψ h z => ?_⟩, fun s t _ _ ψ h => ?_⟩
  · refine congrArg (sol X b T · _ m) ?_
    simp only [List.map_map]
    exact List.map_congr_left fun i _ => Prod.ext rfl (congrArg Vx.g (congr_fun₂ act γ.2 i.2))
  · have c := isSchwartz_solenoidTrace (s := (t.map pairUp).map Vx.g) hT nil (isSchwartz_of_mem_sub h)
    refine (Scal.mem_sub _).2 ⟨⟨c.1, c.2, ?_⟩, fun o => e s ▸ M.ok _ (ne l k) (((Scal.mem_sub _).1 h).2 (nz o))⟩
    rintro x ⟨⟨u, hu, a⟩, u', hu', c⟩ m
    obtain rfl : pm Sᶜ (u, u') = x := Prod.ext a c
    have (w : Fin n × Fin n' → Af K) := ((Scal.mem_sub _).1 h).1.2.2 (pc X b 0 (pm Sᶜ (u, u')))
      ⟨_, Md.levi_mem_cong (m := (u, u')) ⟨hu, hu'⟩, (Sh.Face.part_levi_eq_levi_leviPart ..).trans Md.cell_zero.symm⟩ (pc X b w m)
    simp only [parabolicCell_mul, mulVec_zero, add_zero] at this
    simp only [sol, this]
    exact integ_congr (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub h) m) fun U t _ => tau_wild hT t (by simp [Sh.Face.leviPart_apply, part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le])
  · exact (Scal.mem_null _).2 fun o => e s ▸ M.bd _ (ne l k) (((Scal.mem_sub _).1 h).2 (nz o)) ((Scal.mem_null _).1 z (nz o))
  refine (Scal.mem_null _).2 fun o => (o (funext fun m => ?_)).elim
  simp only [List.map_map]
  rw [← ArtinSoluble.Z.K.cob_map _ (sol X b T · ψ), ArtinSoluble.Z.K.cob_apply]
  exact (integ_cob (c := (tau X b T · m)) (fun _ _ => tau_dist hT _ _) (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub h) m)).symm.trans
    (integ_eq_zero (isSchwartz_unipotent_slice (isSchwartz_of_mem_sub h) m) fun U t _ => tau_closed hT _ _ t)

theorem period (nil : IsNilpotent (p : R)) (ht : IsTorus t₀) (δ m) :
    kuhn (fun s => tau X b T (s.map (·, δ)) m (integralAdelicVectors n n' K)) (fun I => rad b (∑ i ∈ I, t₀ i)) = 1 := by
  have e : (integralAdelicVectors n n' K : Set (Fin n × Fin n' → Af K)) = zt X b 1 ⁻¹' {z | ∀ i, z i ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K} :=
    Set.ext fun z => Set.mem_univ_pi.trans (forall₂_congr fun i (v : Pl K) => by
      by_cases h : v ∈ X.P <;> simp [offDiagEquiv_apply, sg, ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, h])
  have l := isTest_integralAdelicVectors (n := n) (n' := n') (K := K)
  replace ht := mem_integralAdelicVectors_of_isTorus ht
  generalize integralAdelicVectors n n' K = L at *
  rename' t₀ => t
  refine .trans ?_ ((tau_period hT nil l ht m).trans (.trans (by simp only [tau, e, Homeomorph.image_preimage]; simp) hT.period))
  have := kuhn_base t (c := fun s : List (_ × _) => tau X b T (s.map fun x => (rad b x.1, x.2)) m L)
    (fun s => (ArtinSoluble.Z.K.cob_map _ (tau X b T · m L) s).symm.trans (tau_closed hT _ _ l)) (fun i s => ?_) δ 1
  · simpa only [Kron.kuhn_map _ _ (tau X b T · m L)] using this
  refine .trans ?_ (tau_left hT ⟨_, rad_mem_par b (t i)⟩ l)
  have : (fun x => algebraMap K (Af K) (t i x)) ∈ L := ht i
  simp [ql, rat_rad, ← rad_add, Function.comp_def, Set.preimage, add_mem_cancel_left (neg_mem this)]

end ArtinAllFields.EF.Op.Bd.LatticeCount
