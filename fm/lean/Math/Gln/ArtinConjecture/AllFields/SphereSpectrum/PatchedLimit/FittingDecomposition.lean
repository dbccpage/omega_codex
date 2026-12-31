import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.DiagramsOfComplexes
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim.FittingDecomposition
open CategoryTheory Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule)
open OperatorCalculus.OperatorSummand (nq nullQuotient_eq_iff_rankAt htpy_iff ho)
variable {R A V T M : Type} [CommRing R] [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup T] [Module A T] [AddCommGroup M] [Module R M]
  {ρ : R →+* Module.End A V} {Y Z P : OperatorCalculus.Cx R} {X N N' : DGModule A} {b : ∀ n, Y.X n →+ V →ₗ[A] X} {b' : ∀ n, Z.X n →+ V →ₗ[A] N} {b'' : ∀ n, P.X n →+ V →ₗ[A] N'} {I : Ideal R}

theorem eq_of_mem (le : I ≤ RingHom.ker ρ) {f : M →+ V →ₗ[A] T} (bal : ∀ (r : R) y v, f (r • y) v = f y (ρ r v)) {y y'} (m : y - y' ∈ I • (⊤ : Submodule R M)) :
    f y = f y' := by
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.smul_induction_on m (fun r k y _ => by ext; simp [bal, show ρ r = 0 from le k]) (by simp +contextual)

variable (t : IsTens ρ Y X b) (t' : IsTens ρ Z N b')
include t

theorem exists_isTens (le : I ≤ RingHom.ker ρ) (θ : Y ⟶ Z) (su : ∀ n z, ∃ y, (θ.f n).hom y - z ∈ I • (⊤ : Submodule R _))
    (inj : ∀ n y, (θ.f n).hom y ∈ I • (⊤ : Submodule R _) → y ∈ I • (⊤ : Submodule R _)) : ∃ c, IsTens ρ Z X c ∧ ∀ n y, c n ((θ.f n).hom y) = b n y := by
  choose s hs using su
  have key {n z} (y) (m : (θ.f n).hom y - z ∈ I • (⊤ : Submodule R _)) : b n (s n z) = b n y :=
    eq_of_mem le (t.bal n) (inj _ _ (by simpa using sub_mem (hs n z) m))
  have e (n y) : b n (s n ((θ.f n).hom y)) = b n y := key y (by simp)
  refine ⟨fun n => .mk' (fun z => b n (s n z)) fun x y => (key (s n x + s n y) ?_).trans (map_add ..),
    ⟨fun n r z v => (LinearMap.congr_fun (key (r • s n z) ?_) v).trans (t.bal ..), fun n z v => t.deg n _ v,
      fun n z v => (t.comm ..).trans (LinearMap.congr_fun (key _ ?_).symm v), fun h => t.ind fun n y v => e n y ▸ h n _ v, fun T _ _ f bal => ?_⟩, e⟩
  · rw [map_add, add_sub_add_comm]; exact add_mem (hs n x) (hs n y)
  · rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ r (hs n z)
  · rw [← OperatorCalculus.OperatorSummand.comm_apply, ← map_sub]; exact Submodule.smul_top_le_comap_smul_top I _ (hs n z)
  · obtain ⟨g, k⟩ := t.lift T (fun n => (f n).comp (θ.f n).hom.toAddMonoidHom) (by simp [bal])
    exact ⟨g, fun n z v => (k ..).trans (LinearMap.congr_fun (eq_of_mem le (bal n) (hs n z)) v)⟩

theorem ext {f g : X →ₗ[A] T} (h : ∀ n y v, f (b n y v) = g (b n y v)) : f = g := LinearMap.ext (t.ind h (by simp +contextual))

include t' in
theorem exists_mp (φ : Y ⟶ Z) : ∃ f : X →ₗ[A] N, ∀ n y v, f (b n y v) = b' n ((φ.f n).hom y) v :=
  t.lift N (fun n => (b' n).comp (φ.f n).hom.toAddMonoidHom) (by simp [t'.bal])

def mp (φ : Y ⟶ Z) : X →ₗ[A] N := (exists_mp t t' φ).choose

@[simp] theorem mp_b (φ n y v) : mp t t' φ (b n y v) = b' n ((φ.f n).hom y) v := (exists_mp t t' φ).choose_spec n y v

theorem mp_mp (t'' : IsTens ρ P N' b'') (φ ψ) : ∀ x, mp t' t'' ψ (mp t t' φ x) = mp t t'' (φ ≫ ψ) x := t.ind (by simp) (by simp +contextual)
theorem mp_id : ∀ x, mp t t (𝟙 Y) x = x := t.ind (by simp) (by simp +contextual)
theorem d_mp (φ) : ∀ x, d (mp t t' φ x) = mp t t' φ (d x) := t.ind (by simp [t.comm, t'.comm, OperatorCalculus.OperatorSummand.comm_apply]) (by simp +contextual)

theorem mp_pow (z : End Y) (k : ℕ) (x) : (mp t t z)^[k] x = mp t t (z ^ k : End Y) x := by
  induction k generalizing x with
  | zero => exact (mp_id t x).symm
  | succ k ih => exact (ih _).trans (mp_mp ..)

theorem ind_deg {Q : X → Prop} {n} (of : ∀ y v, Q (b (-n) y v)) (add : ∀ x y, Q x → Q y → Q (x + y)) : ∀ x ∈ DifferentialGrading.X n, Q x := fun x m => by
  rw [← X.isDG.part_self m]
  refine t.ind (P := fun x => Q (X.isDG.part n x)) (fun i y v => ?_) (by simp +contextual [add]) x
  rw [X.isDG.part_apply _ (t.deg i y v)]
  split_ifs
  · obtain rfl : i = -n := by omega
    exact of y v
  · simpa using of 0 0

theorem mp_mem (φ) {n} : ∀ x ∈ DifferentialGrading.X n, mp t t' φ x ∈ DifferentialGrading.X n :=
  ind_deg t (fun y v => by simpa using t'.deg (-n) _ v) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem homologous {n x} (m : x ∈ DifferentialGrading.X n) (cl : d x = 0) (f g : End Y) (e : nq (Ideal.Quotient.mk (RingHom.ker ρ)) (-n) f = nq _ (-n) g) :
    ∃ y, mp t t f x = mp t t g x + d y := by
  obtain ⟨h, u, α, β, s, s', k⟩ := nullQuotient_eq_iff_rankAt.1 e
  obtain rfl : s = 0 := ModuleCat.hom_ext (Subsingleton.elim (α := _ →ₗ[R] Fin 0 → R) _ _)
  obtain ⟨o, ho⟩ : ∃ o, ρ h * ρ o = 1 := (Ideal.Quotient.mk_surjective.exists.1 u.exists_right_inv).imp fun _ => map_mul_eq_one ρ.kerLift
  have loc {i j} (a : Y.X i ⟶ Y.X j) : ∃ G : X →ₗ[A] X, ∀ y v, G (b i y v) = b j (a.hom y) (ρ o v) := by
    obtain ⟨G, k⟩ := t.lift X (Pi.single i (.mk' (fun y => b j (a.hom y) ∘ₗ ρ o) (by simp [LinearMap.add_comp]))) fun n => by
      obtain rfl | ne := eq_or_ne n i
      exacts [by simp [t.bal, ← Module.End.mul_apply, ((Commute.all o _).map ρ).eq], by simp [ne]]
    exact ⟨G, by simp [k]⟩
  obtain ⟨F, hF⟩ := loc α
  obtain ⟨G, hG⟩ := loc β
  suffices ∀ x ∈ DifferentialGrading.X n, mp t t f x = mp t t g x + d (F x) + G (d x) from ⟨F x, by simpa [cl] using this x m⟩
  refine ind_deg t (fun y v => ?_) fun _ _ a b => by simp only [map_add, a, b]; abel
  have : b _ (h • ((f.f _).hom y - (g.f _).hom y) - (Y.d _ _).hom (α.hom y) - β.hom ((Y.d _ _).hom y)) = b (-n) (s'.hom 0) :=
    eq_of_mem Ideal.mk_ker.le (t.bal _) (OperatorCalculus.OperatorSummand.mem_of k ⟨⟨fun φ => φ.hom y, fun _ _ => rfl⟩, fun _ _ => rfl⟩ rfl)
  replace this := LinearMap.congr_fun this (ρ o v)
  simp only [map_sub, LinearMap.sub_apply, t.bal, show ρ h (ρ o v) = v from LinearMap.congr_fun ho v, map_zero, LinearMap.zero_apply] at this
  simp only [mp_b, hF, t.comm, hG]
  rw [sub_add_cancel]
  linear_combination (norm := abel) this

theorem fitting {z : End Y} (m : OperatorCalculus.Model I z) (nil : OperatorCalculus.Nil (Ideal.Quotient.mk (RingHom.ker ρ)) (z - OperatorCalculus.OperatorSummand.proj m * z)) (k : HomotopyEquiv Z m.P) :
    Pat.Fitting (mp t t z) ∧ Pat.Localises (mp t t z) (mp t t' (m.π ≫ k.inv)) := by
  have eq {Y : OperatorCalculus.Cx R} {f g : End Y} (h : OperatorCalculus.Htpy f g) (i) : nq (Ideal.Quotient.mk (RingHom.ker ρ)) i f = nq _ i g := nullQuotient_eq_iff_rankAt.2 (h.null _ i)
  let p := OperatorCalculus.OperatorSummand.proj m
  let q (n : ℤ) := nq (Y := Y) (Ideal.Quotient.mk (RingHom.ker ρ)) (-n)
  obtain ⟨v, l, r⟩ : ∃ v : End Y, (∀ n, q n (v * z) = q n p) ∧ ∀ n, q n (z * v) = q n p := by
    obtain ⟨e, h⟩ := m.inv
    have c := m.comm.some
    have o := reassoc_of% m.ι_π
    refine ⟨m.π ≫ e.inv ≫ m.ι, fun n => eq ⟨?_⟩ _, fun n => eq ⟨?_⟩ _⟩
    · have a := c.compRight (m.π ≫ e.inv ≫ m.ι)
      have b := (e.homotopyHomInvId.compRightId m.ι).compLeft m.π
      simp only [h, Category.assoc, o] at a b
      exact a.trans b
    · have a := c.symm.compLeft (m.π ≫ e.inv ≫ m.ι)
      have b := (e.homotopyInvHomId.compRightId m.ι).compLeft m.π
      simp only [h, Category.assoc, o] at a b
      exact a.trans b
  have abs (n) : ∃ j : ℕ, q n (z ^ j) = q n (z ^ j) * q n p := ((OperatorCalculus.OperatorSummand.nil_iff (OperatorCalculus.OperatorSummand.idem m) m.comm).1 nil (-n)).imp fun j e => by
    rw [sub_mul, one_mul, map_sub, sub_eq_zero, map_mul] at e
    refine e.trans ?_
    rw [map_pow]; exact (OperatorCalculus.OperatorSummand.commute_nq_of_htpy (f := p) (g := z) m.comm).pow_right j
  have dv (n) (j : ℕ) : ∃ u, q n p = q n (u * z ^ j) := ⟨v ^ (j + 1) * z, by
    have c : Commute (q n v) (q n z) := (l n).trans (r n).symm
    rw [mul_assoc, ← pow_succ', map_mul, map_pow, map_pow, ← c.mul_pow, ← map_mul, l, ← map_pow, (OperatorCalculus.OperatorSummand.idem m).pow_succ_eq]⟩
  have bd {n x} (mx : x ∈ DifferentialGrading.X n) (cl : d x = 0) {f u g : End Y} (e : q n f = q n (u * g)) : (∃ y, d y = mp t t g x) → ∃ y, d y = mp t t f x := fun ⟨y, a⟩ =>
    let ⟨y', b⟩ := homologous t mx cl _ _ e; ⟨mp t t u y + y', by rw [b, map_add, d_mp, a, mp_mp]; rfl⟩
  refine ⟨fun n => (abs n).imp fun j e x mx cl => ⟨⟨_, mp_mem t t v x mx, by simp [d_mp, cl], ?_⟩, ?_⟩,
    fun n y my cl => ⟨_, mp_mem t' t (k.hom ≫ m.ι) y my, by simp [d_mp, cl], ?_⟩, fun n x mx cl => ?_⟩ <;> simp only [mp_pow, mp_mp]
  · exact homologous t mx cl (z ^ j) (z ^ (j + 1) * v) (e.trans (by rw [← r, ← map_mul, pow_succ, mul_assoc]))
  · have c : Commute (q n v) (q n z) := (l n).trans (r n).symm
    refine bd mx cl (u := v) (e.trans ?_)
    simp only [← r, map_mul, map_pow]; rw [(c.pow_right _).eq, pow_succ, mul_assoc]
  · simpa only [mp_id, Category.assoc, reassoc_of% m.ι_π] using homologous t' my cl _ _ (eq ⟨k.homotopyHomInvId⟩ _)
  · refine ⟨fun ⟨y, a⟩ => (abs n).imp fun j e => bd mx cl (u := z ^ j) (g := (m.π ≫ k.inv) ≫ k.hom ≫ m.ι) ?_ ⟨mp t' t (k.hom ≫ m.ι) y, by rw [d_mp, a, mp_mp]⟩, fun ⟨j, a⟩ => ?_⟩
    · rw [map_mul]; exact e.trans (congrArg _ (eq ⟨((k.homotopyInvHomId.compRightId m.ι).compLeft m.π).symm⟩ _))
    · obtain ⟨y, e⟩ := bd mx cl (dv n j).choose_spec a
      exact ⟨mp t t' (m.π ≫ k.inv) y, by simp only [d_mp, e, mp_mp, p, OperatorCalculus.OperatorSummand.proj, Category.assoc, reassoc_of% m.ι_π]⟩

end ArtinAllFields.SphereSpectrum.Lim.FittingDecomposition
