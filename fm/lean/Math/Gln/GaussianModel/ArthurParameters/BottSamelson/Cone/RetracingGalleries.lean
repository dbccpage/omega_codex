import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Defs

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety
variable {k R S P : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [AddCommGroup P] {T : Tower k P} {d : ℕ} (ξ : P →+ ℤ)

def Gal.back (d : ℕ) (m : Gal R) : Gal R := fun j => if 2 * j < d then m j else (m (d - 1 - j))⁻¹

theorem Gal.map_back (f : R →+* S) (m : Gal R) : (m.back d).map f = (m.map f).back d := funext fun j => by simp only [back, map]; split_ifs <;> simp

theorem exists_char_lift {I : Ideal R} (nil : IsNilpotent I) (χ : AddChar (Fin d → ℤ) (R ⧸ I)) : ∃ ψ : AddChar (Fin d → ℤ) R, ∀ g, Ideal.Quotient.mk I (ψ g) = χ g := by
  obtain ⟨ψ, e⟩ := Module.projective_lifting_property (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)).toAdditive.toIntLinearMap
    χ.toMonoidHom.toHomUnits.toAdditiveRight.toIntLinearMap fun u =>
      have ⟨a, e⟩ := Ideal.Quotient.mk_surjective u.toMul.1
      ⟨.ofMul (nil.isUnit_quotient_mk_iff.1 (e ▸ u.toMul.isUnit)).unit, Units.ext e⟩
  exact ⟨⟨fun g => (ψ g).toMul, by simp, by simp⟩, fun g => congr(($e g).toMul.1)⟩

namespace Tower.Model
variable (M : T.Model d)

def retracing : (M.variety (fine d ξ)).Point :=
  Coords.pt ⟨(M.coords (((univ k).back d).map (algebraMap _ (FractionRing (StepCoordinateRing k))))).eval, (M.coords _).relevant⟩

theorem form_mem_retracing {g f} (h : f ∈ M.deg (fine d ξ) g) : f ∈ (M.retracing ξ).ideal ↔ value ((univ k).back d) f.1 = 0 := by
  refine (Coords.mem_pt (X := M.variety (fine d ξ)) _ h).trans ?_
  rw [← IsFractionRing.to_map_eq_zero_iff (K := FractionRing (StepCoordinateRing k)) (x := value _ _), ← IsScalarTower.toAlgHom_apply k, map_value]; rfl

theorem mem_retracing {f : M.A} : f ∈ (M.retracing ξ).ideal ↔ value (orbit (fun j a => fine d ξ (T.γ j a)) ((univ k).back d)) f.1 = 0 := by
  have (g) (m : Gal (StepCoordinateRing k)) : (value (orbit (fun j a => fine d ξ (T.γ j a)) m) f.1).coeff g = value m (DirectSum.decompose (M.deg (fine d ξ)) f g).1.1 := by
    refine M.induction (fun l f h => ?_) (by simp +contextual) f
    have h := forms_comp (fine d ξ) h
    obtain rfl | ne := eq_or_ne (fine d ξ l) g
    exacts [by simp [value_orbit h, DirectSum.decompose_of_mem_same (M.deg (fine d ξ)) (x := f) h], by
      simp [value_orbit h, DirectSum.decompose_of_mem_ne (M.deg (fine d ξ)) (x := f) h ne, ne]]
  refine (Ideal.IsHomogeneous.mem_iff (A := M.A) (M.deg (fine d ξ)) (M.retracing ξ).homog.out (x := f)).trans ((forall_congr' fun g =>
    (M.form_mem_retracing ξ (Subtype.prop _)).trans (this g _).symm.congr_left).trans ⟨fun h => by ext1; ext1; exact h _, by simp +contextual⟩)

theorem value_back {f : M.A} (h : f ∈ (M.retracing ξ).ideal) (χ) (m : Gal R) : value (Word.scale (fun j a => plain P d (T.γ j a)) χ (m.back d)) f.1 = 0 := by
  let J : Ideal M.A := RingHom.ker ((value (Word.scale (fun j a => plain P d (T.γ j a)) χ (m.back d))).comp M.A.val)
  refine Variety.le_of_forms (I := (M.retracing ξ).ideal) (J := J) ?_ h
  rintro ⟨g, f : M.A, p⟩ h
  have := congr(value m $((M.form_mem_retracing ξ p).1 h))
  rw [map_value, Gal.map_back, map_univ, map_zero] at this
  exact ((M.scaling ξ).part_le g p R χ _).trans (mul_eq_zero_of_right _ this)

end Tower.Model
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word RamanujanBound Variety Loop
open scoped LaurentSeries
variable (w : List C.Node) {k : Type} [Field k] [Algebra k R] {m m' : Gal R} {D : List C.Node}

def Retraces (m : Gal R) : Prop := ∀ j ≤ w.length, (G.chamber w m j)⁻¹ * G.chamber w m (w.length - j) ∈ G.I (loop R)

theorem chamber_back {j} (l : j ≤ (D ++ D.reverse).length) :
    G.chamber (D ++ D.reverse) (m.back (D ++ D.reverse).length) j = G.chamber (D ++ D.reverse) m (min j ((D ++ D.reverse).length - j)) := by
  have len : (D ++ D.reverse).length = 2 * D.length := by simp [two_mul]
  have rev : (D ++ D.reverse).reverse = D ++ D.reverse := by simp
  generalize D ++ D.reverse = w at *
  induction j with
  | zero => simp
  | succ j ih =>
    rw [chamber, ih (by omega), Gal.back]
    split_ifs
    · rw [min_eq_left (by omega), min_eq_left (by omega), chamber]
    rw [show min j (w.length - j) = w.length - 1 - j + 1 by omega, show min (j + 1) _ = w.length - 1 - j by omega, chamber, step, ← List.getElem?_reverse l, rev]
    simp [step]

theorem retraces_back (m : Gal R) : G.Retraces (D ++ D.reverse) (m.back (D ++ D.reverse).length) := fun j l => by
  rw [G.chamber_back l, G.chamber_back (Nat.sub_le ..), Nat.sub_sub_self l, min_comm]; simp

namespace Retraces
variable {G w}

theorem of_same (h : G.Retraces w m) (s : G.SameChambers w m m' w.length) : G.Retraces w m' := fun j l => by
  simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (s j l)) (h j l)) (s _ (Nat.sub_le _ j))

theorem of_value (h : G.Retraces w m) (M : (G.tower w k).Model w.length) (e : ∀ f : M.A, value m f.1 = value m' f.1) : G.Retraces w m' :=
  h.of_same fun j l => G.proUnipotentIwahori_le _ ((G.same_iff le_rfl).1 (M.same e) j l)

theorem of_ker {A : Type} [CommRing A] {m : Gal A} {f : A →+* R} (h : G.Retraces w (m.map f)) (g : A →+* S) (le : ∀ a, f a = 0 → g a = 0) : G.Retraces w (m.map g) := fun j l => by
  have := (G.mem_I_iff.1 (h j l)).2
  refine G.mem_I_iff.2 ⟨mul_mem (inv_mem (G.chamber_mem _ _ _)) (G.chamber_mem _ _ _), ?_⟩
  simp only [← map_chamber, ← map_inv, ← map_mul, mem_pow] at this ⊢
  exact fun a b i p => le _ (this a b i p)

theorem map (h : G.Retraces w m) (f : R →+* S) : G.Retraces w (m.map f) := of_ker (f := .id R) h f (by simp)

theorem scale (h : G.Retraces w m) (χ) : G.Retraces w (Word.scale (degrees (slope w)) χ m) := fun j l => by
  have (ρ : Rˣ) {g} (h : g ∈ G.I (loop R)) : GeneralLinearGroup.map (rotate ρ) g ∈ G.I (loop R) :=
    G.map_mem_group _ (fun _ _ m => mem_pow.2 fun i l => by simp [mem_pow.1 m i l]) h
  simpa [chamber_scale, mul_assoc] using mul_mem (mul_mem (inv_mem (G.loopTorus_mem (shiftAt w χ j))) (this (χ.val_isUnit (0, 0, 1)).unit (h j l)))
    (G.loopTorus_mem (shiftAt w χ (w.length - j)))

theorem orbit {Γ : Type} [AddCommGroup Γ] (h : G.Retraces w m) (e : Degree ι →+ Γ) : G.Retraces w (Word.orbit (fun j a => e (degrees (slope w) j a)) m) := by
  have (γ : ℕ → Fin 2 → Degree ι) (χ : AddChar Γ (AddMonoidAlgebra R Γ)) : Word.scale (fun j a => e (γ j a)) χ = Word.scale γ (χ.compAddMonoidHom e) := by
    funext; simp [Word.scale]
  rw [Word.orbit, this]; exact (h.map _).scale _

theorem exists_field [IsDomain R] (h : G.Retraces w m) :
    ∃ (U : Type) (_ : Field U) (_ : Algebra k U) (u : Gal U), G.Retraces w u ∧ ∀ f : StepCoordinateRing k, value u f = 0 → value m f = 0 :=
  ⟨FractionRing R, inferInstance, inferInstance, _, h.map (IsScalarTower.toAlgHom k R (FractionRing R) : R →+* FractionRing R),
    fun f z => IsFractionRing.to_map_eq_zero_iff.1 ((map_value (IsScalarTower.toAlgHom k R (FractionRing R)) m f).trans z)⟩

theorem back (h : G.Retraces (D ++ D.reverse) m) : G.SameChambers (D ++ D.reverse) (m.back (D ++ D.reverse).length) m (D ++ D.reverse).length := fun j l => by
  rw [G.chamber_back l, min_def]; split_ifs
  exacts [by simp, by simpa using inv_mem (h j l)]

end Retraces

variable {T : Tower k ((ι → ℤ) × ℤ)} (eq : T = G.tower (D ++ D.reverse) k) (M : T.Model (D ++ D.reverse).length) (ξ : (ι → ℤ) × ℤ →+ ℤ)
include eq

theorem retraces_iff [IsLocalRing R] : G.Retraces (D ++ D.reverse) m ↔ ∀ f : M.A, f ∈ (M.retracing ξ).ideal → value m f.1 = 0 := by
  subst eq
  refine ⟨fun h f z => ((G.sameChambers_iff (k := k) le_rfl).1 h.back).elim fun χ s => (M.le f.2 _ _ _ s).symm.trans (M.value_back ξ z χ m), fun h => ?_⟩
  obtain ⟨U, _, _, u, r, ker⟩ := ((G.retraces_back (D := D) (univ k)).orbit (fine (D ++ D.reverse).length ξ)).exists_field (k := k)
  replace ker (f : M.A) (z) := (M.mem_retracing ξ (f := f)).2 (ker f.1 z)
  let p := (IsLocalRing.maximalIdeal R).comap ((value m).comp M.A.val)
  let α : Localization.AtPrime p →ₐ[k] U := IsLocalization.liftAlgHom (M := p.primeCompl) (f := (value u).comp M.A.val)
    fun a => Ne.isUnit fun z => a.2 (Ideal.mem_comap.2 (Set.mem_of_eq_of_mem (h _ (ker _ z)) (zero_mem _)))
  let β : Localization.AtPrime p →ₐ[k] R := IsLocalization.liftAlgHom (M := p.primeCompl) (f := (value m).comp M.A.val) fun a => not_not.1 a.2
  have a (f : M.A) : α (algebraMap _ _ f) = value u f.1 := IsLocalization.lift_eq ..
  have b (f : M.A) : β (algebraMap _ _ f) = value m f.1 := IsLocalization.lift_eq ..
  obtain ⟨s, mem, no⟩ := Set.not_subset.1 fun l : M.irr ≤ p => Ideal.IsPrime.ne_top' (M.eq_top (J := IsLocalRing.maximalIdeal R) m fun _ h => Ideal.le_radical (l h))
  obtain ⟨l, e⟩ := M.lift (IsScalarTower.toAlgHom k M.A (Localization.AtPrime p))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ mem) (IsLocalization.map_units _ (⟨s, no⟩ : p.primeCompl)))
  refine ((r.of_value (m' := l.map α) M fun f => by rw [← map_value, e]; exact (a f).symm).of_ker (β : _ →+* R) fun x (z : α x = 0) => ?_).of_value M
    fun f => by rw [← map_value, e]; exact b f
  obtain ⟨⟨f, s⟩, e⟩ := IsLocalization.surj p.primeCompl x
  refine ((IsLocalization.map_units _ s).map β).mul_left_eq_zero.1 ((map_mul β ..).symm.trans ?_)
  rw [e, b]; exact h f (ker f (by rw [← a, ← e, map_mul, z, zero_mul]))

theorem retracing_le {K : Type} [Field K] [Algebra k K] {m : Gal K} : (M.scaling ξ).point (M.retracing ξ) ≤ (M.coords m).pt ↔ G.Retraces (D ++ D.reverse) m :=
  (@Coords.mem_zeros _ _ _ _ _ _ (M.coords m) _ ((M.scaling ξ).point (M.retracing ξ)).homog).trans (G.retraces_iff eq M ξ).symm

theorem smooth_retracing {z : M.X.Point} (h : z.ideal = (M.retracing ξ).ideal) : (M.X.cut z.ideal).SmoothAlong ⊥ := fun x _ => .of_comp_surjective fun B _ _ I sq ψ => by
  have nil : IsNilpotent I := ⟨2, sq⟩
  let φ : M.A →ₐ[k] Localization.AtPrime x.ideal := (IsScalarTower.toAlgHom k (M.X.cut z.ideal).A _).comp (M.X.cutMap z.ideal).alg
  obtain ⟨s, p, q⟩ := Set.not_subset.1 ((M.X.cutMap z.ideal).irr_not_le x)
  obtain ⟨m, e⟩ := M.lift φ (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ p) (IsLocalization.map_units _ (⟨_, q⟩ : x.ideal.primeCompl)))
  have r := ((G.retraces_iff eq M ξ (m := m)).2 fun f m => (e f).trans
    ((congrArg (algebraMap (M.X.cut z.ideal).A _) (Ideal.Quotient.eq_zero_iff_mem.2 (h.ge m))).trans (map_zero _))).map (ψ : _ →+* B ⧸ I)
  subst eq
  obtain ⟨χ, same⟩ := (G.sameChambers_iff (k := k) le_rfl).1 r.back
  obtain ⟨⟨l, el⟩, χ', eχ⟩ := And.intro ((m.map (ψ : _ →+* B ⧸ I)).exists_lift nil) (exists_char_lift nil χ)
  let v : (M.X.cut z.ideal).A →ₐ[k] B := Ideal.Quotient.liftₐ z.ideal ((value _).comp M.A.val) fun f m => M.value_back ξ (h.le m) χ' l
  have val (a) : Ideal.Quotient.mk I (v a) = ψ (algebraMap _ _ a) := by
    obtain ⟨f : M.A⟩ := a
    change Ideal.Quotient.mkₐ k I (value _ f.1) = ψ (φ f)
    rw [← e, map_value, map_value, ← M.le f.2 _ _ _ same, ← el, ← Gal.map_back]
    exact congrArg (value · f.1) (funext fun j => by apply SL2.ext <;> simp [Word.scale, eχ])
  refine ⟨IsLocalization.liftAlgHom (M := x.ideal.primeCompl) (f := v) fun a => nil.isUnit_quotient_mk_iff.1 (val a ▸ (IsLocalization.map_units _ a).map ψ),
    IsLocalization.algHom_ext x.ideal.primeCompl (AlgHom.ext fun f => .trans ?_ (val f))⟩
  simp [Algebra.algHom]

end ArthurParameters.Chevalley
