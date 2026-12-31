import Gln.ArtinConjecture.AllFields.GaloisPoints.FlagPaths.FiniteSubring
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting
import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {r : MatRep F.G (Fin (n + 1)) O} {c : ℕ}
open Polynomial

inductive HeckeGen (F : Fld E) (n : ℕ) : Type
  | coeff (g : F.G) (i : ℕ) | δ (v : F.Prime) (hv : Wild v) (i : Fin (n + 1)) (g : Dec v) | η (w : F.Prime) (i : Fin (n + 1))

def GPt.heckeGen {R : Type} [CommRing R] (P : GPt F n R) : HeckeGen F n → R
  | .coeff g i => (P.mat g).charpoly.coeff i | .δ v _ i g => P.δ v i g | .η w i => P.η w i

namespace FlagPaths
theorem p_mem : (p : O) ∈ maximalIdeal O := map_natCast (algebraMap ℤ_[p] O) p ▸
  Ideal.mem_comap.1 ((eq_maximalIdeal (Ideal.IsMaximal.under ℤ_[p] (maximalIdeal O))).ge PadicInt.p_nonunit)

theorem mul_tri {sd} {x y : Mat n O} (a : x ∈ tri n O sd) (c : y ∈ tri n O sd) : x * y ∈ tri n O sd ∧ ∀ i, (x * y) i i = x i i * y i i :=
  triangularAlgebraMul_eq_mul_of_triangular 0 a c ▸ triangularAlgebraMul_mem_triangular 0 a c
theorem MatrixCongruent₃.conj {q} {x : Mat n O} (h : MatrixCongruent₃ q x 1) (u : (Mat n O)ˣ) : MatrixCongruent₃ q (u⁻¹.1 * x * u.1) 1 := by
  rw [cg_iff, map_mul, map_mul, cg_iff.1 h, ← map_mul, ← map_mul, mul_one, u.inv_mul]

theorem exists_family {S T : F.Lev} {e a : ℕ} (hr : r.Cont O) (h1 : ∀ g, MatrixCongruent₃ ((p : O) ^ (n + 1)) (r g) 1) (le : S.DeepLE T) (nd : ∀ v, Deep v → v ∉ S.primes) (ha : 2 ≤ a)
    (hw : ∀ v ∈ S.primes, ∀ g ∈ Dec v, MatrixCongruent₃ ((p : O) ^ a) (r g) 1)
    (Fr : ∀ j₀ : F.Prime → Mat n O[X], (∀ v ∈ S.primes, IsUnit (j₀ v) ∧ ∀ g ∈ Dec v, ∀ i l,
      (p : O[X]) ^ a * X ∣ ((r g).map Polynomial.C * j₀ v - j₀ v * (r g).map Polynomial.C) i l) → ∀ m, ∃ x j η, IsFramed r S T j₀ (e + 1) m x j η)
    (u : F.Prime → (Mat n O)ˣ) (hu : ∀ v, Wild v → ∀ g ∈ Dec v, (u v)⁻¹.1 * r g * (u v).1 ∈ tri n O (up v)) (H) (k : ℕ) :
    ∃ (B R : Type) (_ : CommRing B) (_ : CommRing R) (_ : IsLocalRing B) (_ : IsLocalRing R) (_ : Finite R)
      (ι : B →+* R) (ε : B →+* O ⧸ Ideal.span {(p : O) ^ (k + 1)}) (P : GPt F n R), Function.Injective ι ∧ IsLocPt (.std F H) T P ∧
      (∀ j, P.t j ∣ p ∧ ∀ g, (P.x g).a P.t j = 1) ∧ (∃ κ : O →+* R, ∀ v ∈ S.primes, ∃ J, IsUnit J ∧ ∀ g ∈ Dec v, P.mat g * J = J * (r g).map κ) ∧
      (∀ g i l, ∃ b, ι b = P.mat g i l ∧ ε b = md _ (r g i l)) ∧ (∀ w i, ∃ b, ι b = P.η w i ∧ ε b = 0) ∧
      ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, ∃ b, ι b = P.δ v i g ∧ ε b = md _ (((u v)⁻¹.1 * r g * (u v).1) i i) := by
  have hp : (p : O) ∈ maximalIdeal O := p_mem
  have tors v (w : Wild v) g (h : g ∈ Tors v) i : ((u v)⁻¹.1 * r g * (u v).1) i i = 1 := by
    let j : v.D →* F.G := Subgroup.inclusion inf_le_right
    refine kills_tors hp (D := v.D) ⟨⟨fun g => ((u v)⁻¹.1 * r (j g) * (u v).1) i i, by simp⟩, fun g h => ?_⟩
      (fun g => ((sq (p : O)).symm.dvd.trans (pow_dvd_pow _ ha)).trans (by simpa using (hw v (w.mem _) (j g) g.2.1).conj (u v) i i)) ?_ (g := ⟨g, h.1, g.2⟩) (cl_of_mem (K := v.D) ⟨h.1, g.2⟩ ▸ h.2)
    · refine Eq.trans ?_ ((mul_tri (hu v w (j g) g.2.1) (hu v w (j h) h.2.1)).2 i)
      simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply]
      exact .sum _ fun a _ => .mul (.sum _ fun b _ => (IsCont.const _).mul ((hr b a).comp (continuous_subtype_val.subtype_mk _))) (.const _)
  choose j₀ d uj ud j1 path using fun v => exists_path' (u v).isUnit (uni_o (.std F H) v)
  obtain ⟨x, j, η, fr⟩ := Fr j₀ (fun v m => ⟨uj v, fun g d i l => by
    have a := (hw v m g d).map Polynomial.C
    rw [map_pow, map_natCast, map_one] at a
    rw [show ∀ a b : Mat n O[X], a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) from fun _ _ => by noncomm_ring,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact dvd_sub (Finset.dvd_sum fun m _ => mul_dvd_mul (a i m) (j1 v m l))
      ((mul_comm _ _).dvd.trans (Finset.dvd_sum fun m _ => mul_dvd_mul (j1 v i m) (a m l)))⟩) (1 + (k + 1))
  have mq k := Ideal.pow_mem_of_mem _ hp (k + 1) k.succ_pos
  have fq k := finite_quot p O (k := k) dvd_rfl
  have ct g : ∀ᶠ h in nhds g, MatrixCongruent₃ ((p : O[X]) ^ (1 + (k + 1))) (x h) (x g) := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => by
    obtain ⟨_, _⟩ := local_quot (mq (1 + k))
    obtain ⟨m, hm⟩ := pow_le_ker (md ((p : O) ^ (1 + k + 1)))
    obtain ⟨N, -, -, c⟩ := hr i l
    rw [ringJacobson_eq_maximalIdeal] at c
    filter_upwards [c m g, fr.cont.eventually_eq g] with h a e
    rw [← Matrix.sub_apply, sub_eq_sub_iff_sub_eq_sub.1 e]
    simpa [add_assoc] using _root_.map_dvd Polynomial.C ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (hm (Ideal.mul_le_inf a).1))
  have := (local_quot (mq k)).1
  have : CompactSpace F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
  obtain ⟨s, fs, sx, sη⟩ : ∃ s : Set O[X], s.Finite ∧ (∀ g i l, x g i l - Polynomial.C (r g i l) ∈ s) ∧ ∀ w ∈ T.primes, ∀ i, η w i ∈ s :=
    ⟨_, (fr.cont.range_finite.biUnion fun y _ => Set.finite_range (Function.uncurry y)).union (T.primes.finite_toSet.biUnion fun w _ => Set.finite_range (η w)),
      fun g i l => .inl (Set.mem_iUnion₂.2 ⟨_, ⟨g, rfl⟩, (i, l), rfl⟩), fun w m i => .inr (Set.mem_iUnion₂.2 ⟨w, m, i, rfl⟩)⟩
  obtain ⟨B, fB, lB, mB⟩ := exists_subring (O ⧸ Ideal.span {(p : O) ^ (k + 1)}) ((fs.insert 0).image (mapRingHom (md ((p : O) ^ (k + 1)))))
  obtain ⟨A, _, _, φ, ι, fin, ht, reg, dv, hι, inj⟩ := exists_root (mq k) (s := B) fB (n + 1)
  replace path v := path v φ dv
  generalize φ (X - 1) = t at ht reg dv path
  have dp : t ^ (n + 1) ∣ p := by simpa using dv _ hp
  have tp := (dvd_pow_self t n.succ_ne_zero).trans dp
  have eq : φ (Polynomial.C ((p : O) ^ (k + 1))) = p ^ (k + 1) := by simp
  generalize φ (Polynomial.C ((p : O) ^ (k + 1))) = q at ι hι inj eq
  subst eq
  have dm : t ^ n * (t * p ^ (k + 1)) ∣ φ (p ^ (1 + (k + 1))) := by
    rw [← mul_assoc, ← pow_succ, map_pow, map_natCast, pow_add (p : A) 1, pow_one]; exact mul_dvd_mul_right dp _
  have pe : (p : O[X]) ∣ (p : O[X]) ^ (e + 1) * X := (dvd_pow_self _ (by omega)).mul_right _
  have de := dp.trans (map_natCast φ p ▸ _root_.map_dvd φ pe)
  have M (a b : Mat n O[X]) (h : MatrixCongruent₃ _ a b) := (h.map φ).mono dm
  have N (a b : Mat n O[X]) (h : MatrixCongruent₃ _ a b) := (h.map φ).mono de
  have U {a : Mat n O} (h : MatrixCongruent₃ ((p : O) ^ (n + 1)) a 1) : MatrixCongruent₃ (t ^ (n + 1)) (φ.mapMatrix (Polynomial.C.mapMatrix a)) 1 := by
    simpa only [map_one] using ((h.map Polynomial.C).map φ).mono (dv _ (mq n))
  have := fin.comp (RingHom.finite_algebraMap.2 ‹Module.Finite ℤ_[p] O›)
  algebraize_only [(φ.comp Polynomial.C).comp (algebraMap ℤ_[p] O)]
  have : Module.Finite ℤ_[p] A := this
  have fR := finite_quot p A (k := k + 1) dvd_rfl
  have := finite_quot p A ((mul_dvd_mul_right tp _).trans (pow_succ' _ (k + 1)).symm.dvd)
  have pA := Ideal.mem_of_dvd _ tp ht
  obtain ⟨lR, _⟩ := local_quot (Ideal.pow_mem_of_mem _ pA (k + 1) k.succ_pos)
  have unr g (i : g ∈ inertiaOff F.G T.set) := map_one (φ.mapMatrix (m := Fin (n + 1))) ▸ M _ _ (fr.unr g i)
  obtain ⟨w₀, -, f₀, -⟩ := isFrobeniusDense_univ T _ (DeepPrimeGenerators.isTest_coset T (map_one F.ε))
  have η0 w (h : w ∉ T.primes) := fr.η_zero w fun a => h (Finset.mem_sdiff.1 a).1
  obtain ⟨P, hP, et, ex, eη, eδ⟩ := exists_pt (md ((p : A) ^ (k + 1))) (Ideal.Quotient.mk_singleton_self _) pA ht reg H T (x := fun g => φ.mapMatrix (x g))
    (η := fun w a => φ (η w a)) (fun g => (N _ (Polynomial.C.mapMatrix (r g)) (fr.x_near g)).trans (U (h1 g)))
    (unr 1 ⟨_, mt T.mem_primes.2 f₀.notMem, one_mem _⟩) (fun g h => by rw [← map_mul]; exact M _ _ (fr.mul g h)) (fun g => (ct g).mono fun _ => M _ _) unr
    (fun w d => by
      by_cases m : w ∈ T.primes
      · have := fr.chart w (Finset.mem_sdiff.2 ⟨m, nd w d⟩)
        rw [sub_sub] at this
        have sm (a : O[X]) (y : Mat n O[X]) : φ.mapMatrix (a • y) = φ a • φ.mapMatrix y := by ext; simp
        simpa only [map_add, map_one, map_sum, sm, map_pow, map_sub] using M _ _ this
      · simpa [η0 w m] using unr (tau w) ⟨_, mt T.mem_primes.2 m, by have := (isTau_tau d.not_wild).1; first | exact this.1.1 | exact this.1⟩)
    (fun w h => by
      rw [fr.η_zero w fun m => let ⟨a, b⟩ := Finset.mem_sdiff.1 m; h ⟨le.deep _ (T.mem_primes.1 a) (mt S.mem_primes.2 b), T.mem_primes.1 a⟩]; ext; simp)
    (fun w a => Ideal.mem_of_dvd _ (map_natCast φ p ▸ _root_.map_dvd φ (pe.trans (fr.η_near w a))) pA)
    (fun v g => φ.mapMatrix (Polynomial.C.mapMatrix ((u v)⁻¹.1 * r g * (u v).1)))
    (fun v w g h i => (congrArg (φ.comp Polynomial.C) (tors v w g h i)).trans (map_one _)) fun v w => by
      refine ⟨φ.mapMatrix (j v * Polynomial.C.mapMatrix (u v).1), φ ∘ d v, (ud v).map (φ.compLeft _), .trans ?_ (map_o (n := n) (.std F H) v φ ▸ path v),
        fun g d => ⟨tri_map (tri_map (hu v w g d) _) _, U ((h1 g).conj _), ?_⟩⟩
      · simp only [cg_iff, map_mul, cg_iff.1 (N _ _ (fr.j_near v))]
      · simp only [← map_mul, mul_assoc, Units.mul_inv_cancel_left]
        have := cg_iff.1 (M _ (j v * Polynomial.C.mapMatrix (r g)) (fr.frame v (w.mem _) g d))
        rw [cg_iff]; simp only [map_mul] at this ⊢
        exact (mul_assoc ..).symm.trans (this ▸ mul_assoc ..)
  have J v (m : v ∈ S.primes) : ∃ J, IsUnit J ∧ ∀ g ∈ Dec v, P.mat g * J = J * (r g).map (((md _).comp φ).comp Polynomial.C) := by
    refine ⟨(md _).mapMatrix (φ.mapMatrix (j v)), .map _ ?_, fun g d => ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue A), RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, RingHom.mapMatrix_apply,
        (N _ _ (fr.j_near v)).eq (by rw [map_pow, (residue_eq_zero_iff _).2 ht]; simp)]
      exact ((uj v).map φ.mapMatrix).map (residue A).mapMatrix
    · have := cg_iff.1 ((M _ _ (fr.frame v m g d)).mono ((dvd_mul_left _ _).mul_left _))
      simp only [map_mul] at this
      rw [ex]; exact this
  let ε := constantCoeff.comp B.val.toRingHom
  have K f o (m : f - Polynomial.C o ∈ insert 0 s) (h : (p : O[X]) ^ (e + 1) * X ∣ f - Polynomial.C o) :
      ∃ b : B, ι b = md _ (φ f) ∧ ε b = md _ o := by
    have := add_mem (mB _ ⟨_, m, rfl⟩ ⟨k + 1, by
      obtain ⟨g, e⟩ := pe.trans h
      rw [← map_pow, e, mul_pow, ← C_eq_natCast, ← C_pow, map_mul, coe_mapRingHom, map_C, Ideal.Quotient.mk_singleton_self]; simp⟩) (B.algebraMap_mem (md _ o))
    exact ⟨⟨mapRingHom (md _) f, by simpa using this⟩, hι f, (coeff_map _ _).trans (congrArg _ (by simpa [X_dvd_iff, sub_eq_zero] using dvd_of_mul_left_dvd h))⟩
  refine ⟨B, _, _, _, lB, lR, fR, ι.comp B.val.toRingHom, ε, P, (injective_iff_map_eq_zero _).2 fun b e => Subtype.ext (inj _ b.2 e), hP,
    fun j => ⟨by simpa only [(et j).1, map_natCast] using _root_.map_dvd (md ((p : A) ^ (k + 1))) tp, (et j).2⟩, ⟨((md _).comp φ).comp Polynomial.C, J⟩,
    fun g i l => ex g ▸ K _ _ (.inr (sx g i l)) (fr.x_near g i l), fun w i => eη w ▸ K (η w i) 0 ?_ (by simpa using fr.η_near w i),
    fun v w g d i => eδ v w g d i ▸ K (Polynomial.C _) _ (.inl (sub_self _)) (by simp)⟩
  rw [C_0, sub_zero]; exact (em' (w ∈ T.primes)).imp (fun m => congrFun (η0 w m) i) (sη w · i)
end FlagPaths

open FlagPaths in
theorem exists_closure (hr : r.IsRep O (pPlaces p)) (h1 : ∀ g i l, (p : O) ^ (n + 1) ∣ (r g - 1) i l)
    (hs : ∀ y : Mat n O, (p : O) ^ c • y ∈ Submodule.span O (r '' {g | F.ε g = 1}))
    (hw : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i l, (p : O) ^ (2 * (F.q + 3 * c) + n + 1) ∣ (r g - 1) i l)
    (u : Place p → (Mat n O)ˣ)
    (hu : ∀ w ∈ pPlaces p, ∀ g : F.G, (u ((g : 𝔾 p) • w))⁻¹.1 * r g * (u w).1 ∈ tri n O (up (F.prime w))) :
    ∃ S : F.Lev, S.IsDeep ∧ ∀ (A : Set (Place p)) (F' : Fld E) (le : F' ≤ F) (S' : F'.Lev),
      IsStable F.G A → F.G ⊓ epsKer p ≤ F'.G → S.set ⊆ S'.set → ∀ j : ℕ, ∃ m : ℕ, ∀ f : MvPolynomial (HeckeGen F' n) ℤ,
        MvPolynomial.aeval (upt n (.std F' A) S').heckeGen f ∈ maximalIdeal (Y n (.std F' A) S') ^ m →
        (p : O) ^ j ∣ MvPolynomial.aeval (fun
          | .coeff g i => (r (Fld.res le g)).charpoly.coeff i
          | .δ v _ i g => ((u v.place)⁻¹.1 * r (Fld.res le g) * (u v.place).1) i i
          | .η _ _ => 0 : HeckeGen F' n → O) f := by
  obtain ⟨S, dl, -, Fr⟩ := exists_framed (S := wildLev F) hr (fun g => MatrixCongruent₃.mono (h1 g) (dvd_pow_self _ n.succ_ne_zero)) hs isFrobeniusDense_univ
  have d := wildLev_deep.of_deepLE dl
  have : 0 < F.q := by first | exact F.q_pos | exact pow_pos (NeZero.pos p) _
  have H := exists_family hr.cont h1 dl (fun v d => mt mem_wildLev.1 d.not_wild) (by omega)
    (fun v m g d => MatrixCongruent₃.mono (hw v (mem_wildLev.1 m) g d) (pow_dvd_pow _ (by omega))) (Fr (F.q + 3 * c + 1) (by omega))
    (u ·.place) fun v w g (d : (g : 𝔾 p) • v.place = v.place) => by
    have := hu _ w g; rwa [d, Fld.prime_place] at this
  refine ⟨S, d, fun A F' le S' st cyc sub j => ?_⟩
  obtain ⟨B, R, _, _, _, _, _, ι, ε, P, inj, hP, -, -, hx, hη, hδ⟩ := H A j
  have := Finite.of_injective _ inj
  have := isCompleteNoetherianLocal_of_finite₂ B; have := isCompleteNoetherianLocal_of_finite₂ R; have := local_hom ι
  have eD {w : Place p} (d : w.IsDeep F.G) : w.D ⊓ F'.G = w.D ⊓ F.G := le_antisymm (inf_le_inf_left _ le) fun g a => ⟨a.1, cyc ⟨a.2, d.2 a⟩⟩
  obtain ⟨P', res, hP'⟩ := hP.exists_res le st sub fun w d => .inr (by simp only [Place.resDeg, eD d, Frame.deg_std, one_mul])
  have C g : ∃ f : B[X], f.Monic ∧ f.map ι = (P.mat g).charpoly ∧ f.map ε = (r g).charpoly.map (md _) := by
    choose y a b using hx g
    refine ⟨_, (Matrix.of y).charpoly_monic, ?_⟩
    simp only [← Matrix.charpoly_map]
    exact ⟨congrArg _ (Matrix.ext a), congrArg _ (Matrix.ext b)⟩
  have K (val : HeckeGen F' n → O) (h : ∀ a, ∃ b, ι b = P'.heckeGen a ∧ ε b = md _ (val a)) : ∃ m : ℕ, ∀ f : MvPolynomial (HeckeGen F' n) ℤ,
      MvPolynomial.aeval (upt n (.std F' A) S').heckeGen f ∈ maximalIdeal _ ^ m → (p : O) ^ j ∣ MvPolynomial.aeval val f := by
    choose b e₁ e₂ using h
    obtain ⟨π, _, rfl⟩ := IsLocPt.exists_hom (b := .std F' A) hP'
    refine (pow_le_ker π).imp fun m l f h => (pow_dvd_pow _ j.le_succ).trans ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)
    have ev {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x : g (MvPolynomial.aeval x f) = MvPolynomial.aeval (fun a => g (x a)) f :=
      MvPolynomial.comp_aeval_apply _ g.toIntAlgHom f
    have : MvPolynomial.aeval b f = 0 := inj (by
      rw [map_zero, ← RingHom.mem_ker.1 (l h), ev, ev]
      exact congrArg (MvPolynomial.aeval · f) (funext fun a => by cases a <;> simp [e₁, GPt.heckeGen, Matrix.charpoly_map]))
    rw [ev, ← funext e₂, ← ev, this, map_zero]
  apply K
  rintro (⟨g, i⟩ | ⟨v, w, i, g⟩ | ⟨w, i⟩) <;> dsimp only [GPt.heckeGen]
  · obtain ⟨f, -, a, b⟩ := C (Fld.res le g)
    exact ⟨f.coeff i, by simp only [← coeff_map, a, b, GPt.mat, res.t, res.x, and_self]⟩
  · obtain ⟨a, e⟩ : ∃ a : F.G, (a : 𝔾 p) • (F.prime v.place).place = v.place := ⟨⟨_, F.mover_mem v.place⟩⁻¹, inv_smul_eq_iff.2 (F.mover_smul _).symm⟩
    have e' : ((a⁻¹ : F.G) : 𝔾 p) • v.place = _ := inv_smul_eq_iff.2 e.symm
    have w' : Wild (F.prime v.place) := mem_wildLev.1 ((wildLev F).prime_mem_primes.2 w)
    have dg : (Fld.res le g : 𝔾 p) • v.place = v.place := g.2
    have d : a⁻¹ * Fld.res le g * a ∈ Dec (F.prime v.place) :=
      show ((a⁻¹ * Fld.res le g * a : F.G) : 𝔾 p) • (F.prime v.place).place = _ by rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, e, dg, e']
    refine (hδ _ w' _ d i).imp fun b h => ⟨?_, h.2.trans (congrArg _ ?_)⟩
    · rw [h.1, ← (hP.unipotentConj_flagAt w' (a := a) d (e.symm ▸ res.k v w)).2.1 i]
      simp [GPt.δ, GPt.loc, res.t, res.x, mul_assoc]
    have t₁ := hu _ w a⁻¹; have t₂ := hu _ w (Fld.res le g); have t₃ := hu _ w' a
    rw [e'] at t₁; rw [dg] at t₂; rw [e, Fld.prime_place] at t₃
    have := (mul_tri (mul_tri t₁ t₂).1 t₃).2 i
    rw [(mul_tri t₁ t₂).2, mul_right_comm (G := O), ← (mul_tri t₁ t₃).2] at this
    have c (y : Mat n O) : r a⁻¹ * (r a * y) = y := by rw [← mul_assoc, ← map_mul]; simp
    simpa only [map_mul, mul_assoc, Units.mul_inv_cancel_left, c, Units.inv_mul, Matrix.one_apply_eq, one_mul] using this
  obtain dw | dw := em' (Deep w)
  · exact ⟨0, by simp [hP'.η_zero w fun a => dw a.1]⟩
  have ch := res.η w dw
  obtain d | d := em' (w.place.IsDeep F.G)
  · have := ch.1 i
    rw [hP.η_zero _ fun a => d (DeepPrimeGenerators.deep_prime.1 a.1), Set.range_zero, Ideal.mem_span_singleton, zero_dvd_iff] at this
    exact ⟨0, by simp [this]⟩
  obtain ⟨f, mo, ef, -⟩ := C (frob (F.prime w.place))
  choose η e₁ e₂ using hη (F.prime w.place)
  have hφ : w.place.IsFrob F.G (Fld.res le (frob w)) := ⟨le (frob w).2, by rw [Place.resDeg, ← eD d]; exact (isFrob_frob w).2⟩
  have hτ : ↑(Fld.res le (tau w)) ∈ w.place.I := by have := (isTau_tau dw.not_wild).1; first | exact this.1.1 | exact this.1
  have c1 g : (P.mat g).charpoly.map (residue R) = (X - 1) ^ (n + 1) := by
    rw [← Matrix.charpoly_map, GPt.mat, map_toMat, show (P.x g).y.map (residue R) = (1 : Mat n R).map (residue R) from
      Matrix.ext fun i l => Ideal.Quotient.eq.2 (hP.mem (.y g i l))]
    simp [Matrix.charpoly_one]
  have mη v i : P.η v i ∈ maximalIdeal R := sub_zero (P.η v i) ▸ hP.mem (.η v i)
  obtain ⟨η', h, -⟩ := existsUnique_chartAt (η := η) (fun u => hP.p_mem (map_natCast ι p ▸ u.map ι)) mo
    (Polynomial.map_injective _ (ResidueField.map ι).injective (by rw [Polynomial.map_map, ResidueField.map_comp_residue, ← Polynomial.map_map, ef, c1]; simp))
    (fun i u => mη _ i (e₁ i ▸ u.map ι)) (.std F A) d hφ hτ
  have h' := h.map mo ι
  rw [ef, show ι ∘ η = _ from funext e₁] at h'
  exact ⟨η' i, congrFun ((existsUnique_chartAt hP.p_mem (Matrix.charpoly_monic _) (c1 _) (mη _) _ d hφ hτ).unique h' ch) i,
    (Ideal.span_le (I := RingHom.ker ε)).2 (Set.range_subset_iff.2 e₂) (h.1 i)⟩

end ArtinAllFields.Gal
