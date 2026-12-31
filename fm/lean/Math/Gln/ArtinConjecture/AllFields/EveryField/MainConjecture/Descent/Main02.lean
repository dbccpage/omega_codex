import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.BaseCase
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Point
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter IsLocalRing ArtinSoluble.CA Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n : ℕ} {R B : Type} [CommRing R] [IsCNL R] [CommRing B]
  {P : Rep p n R} {𝔞 : Ideal R} {A : Set (Place p)}

theorem MatCongruent.mat {I : Ideal B} {x y : Mat n B} (h : MatCongruent I x y) (t) : MatCongruent I (toMat t x) (toMat t y) := by unfold MatCongruent at *; rw [map_toMat, map_toMat, h]
theorem MatCongruent.mono {I J : Ideal B} {x y : Mat n B} (h : MatCongruent I x y) (l : I ≤ J) : MatCongruent J x y := cg_iff.2 fun i k => l (cg_iff.1 h i k)
theorem val_t (t : Fin n → R) : val ∘ C ∘ t = t := funext fun _ => eval_C
theorem val_map (y : Mat n R) : (y.map C).map val = y := val_C y
open Classical in
variable (n R A) in
def flags (w : Place p) : Mat n R[X] := path n (X + 1) (w ∉ A) (w ∈ E.P)
theorem val_flags (w) : (flags (E := E) n R A w).map val = 1 := by rw [flags, path_map]; simp [path_zero]

theorem IsStart.normal {N : ℕ} {𝔟} {y : F.G → _} (h : IsStart K P 𝔞 A C (.span {(p : R[X]) ^ N}) 𝔟 (flags (E := E) n R A) y)
    (vy : ∀ g, (y g).map val = P.x g) {w} (m : w ∈ pPlaces p) :
    ∃ j, MatCongruent ((maximalIdeal R).map C) j (flags (E := E) n R A w) ∧ j.map val = 1 ∧ IsUnit ((toMat (C ∘ P.t) j).map (red ((p : R[X]) ^ N))) ∧
      ∀ g : F.G, ↑g ∈ w.D → MatCongruent (.span {(p : R[X]) ^ N}) (triangularAlgebraMul (C ∘ P.t) (y g) j) (triangularAlgebraMul (C ∘ P.t) j ((P.x g).map C)) := by
  obtain ⟨j, cj, u, H⟩ := h.frame w m
  have c1 := cj.map val (J := maximalIdeal R) (Ideal.map_le_iff_le_comap.2 fun r m => by simpa using m)
  rw [val_flags] at c1
  obtain ⟨d, a, b⟩ : ∃ d : Mat n R, triangularAlgebraMul P.t (j.map val) d = 1 ∧ triangularAlgebraMul P.t d (j.map val) = 1 := isUnit_iff_exists.1 (c1.unit (t := P.t) isUnit_one)
  have cd := c1.symm.mul (.refl d) P.t
  rw [a, one_orderMul] at cd
  refine ⟨triangularAlgebraMul (C ∘ P.t) j (d.map C), by simpa using cj.mul (cd.map C Ideal.le_comap_map) (C ∘ P.t), by rwa [map_orderMul, val_t, val_map], ?_, fun g m => ?_⟩
  · have := u.mul ((cd.unit (t := P.t) isUnit_one).map (omap _ C) |>.map (omap _ (red ((p : R[X]) ^ N))))
    rw [← map_mul] at this
    rw [map_toMat]; exact this.map (Ot.mat _)
  have k := (((MatCongruent.refl d).mul ((H g m).map val (J := .span {(p : R) ^ N}) (by simp)) P.t).mul (.refl d) P.t)
  simp only [map_orderMul, val_t, val_map, vy, orderMul_assoc, a, orderMul_one] at k
  rw [← orderMul_assoc, b, one_orderMul] at k
  refine .trans (by rw [← orderMul_assoc]; exact (H g m).mul (.refl _) _) ?_
  simpa only [map_orderMul, orderMul_assoc] using (MatCongruent.refl j).mul (k.symm.map C (J := .span {(p : R[X]) ^ N}) (by simp)) (C ∘ P.t)

variable [Algebra ℤ_[p] R]
theorem IsStart.reached [Module.Finite ℤ_[p] R] (flat : (p : R) ∈ nonZeroDivisors R) (ne : 𝔞 ≠ ⊤) {a c d e : ℕ} (ha : a = 2 * (K.q + 3 * c) + 1) (he : a < d + e) (op : (p : R) ^ e ∈ 𝔞)
    (dv : ∀ j, P.t j ∣ (p : R) ^ d) (dw : ∀ i k, wt P.t i k ∣ (p : R) ^ d) (sp : ∀ y, (p : R) ^ c • y ∈ Submodule.span R ((fun g : K.G => toMat P.t (P.x g)) '' {g | K.ε g = 1}))
    {y : F.G → _} (h : IsStart K P 𝔞 A C (.span {(p : R[X]) ^ (d + e + a)}) (𝔞.map C ⊓ RingHom.ker val) (flags (E := E) n R A) y) : Reached P 𝔞 F := by
  have vy (g) : (y g).map val = P.x g := Matrix.ext fun i k => by simpa [sub_eq_zero] using (cg_iff.1 (h.near g) i k).2
  have cy (g) : MatCongruent (𝔞.map C) (y g) ((P.x g).map C) := cg_iff.2 fun i k => (cg_iff.1 (h.near g) i k).1
  choose j j1 j2 j3 j4 using fun v : (wildLev F).primes => h.normal vy (mem_wildLev.1 v.2)
  have rep := h.clean.isRep
  obtain ⟨r, hr⟩ : ∃ r : F.G →* Mat n R, ∀ g, r g = toMat P.t (P.x g) := ⟨(Ot.mat P.t).toMonoidHom.comp (hom h.clean), fun _ => rfl⟩
  have hC (g) : C.mapMatrix (r g) = toMat (C ∘ P.t) ((P.x g).map C) := hr g ▸ map_toMat ..
  obtain ⟨T, x, mul, sm, near, cv, fr, ch⟩ := newton flat (S := wildLev F) r (fun g ⟨w, a, b⟩ => by rw [hr, rep.unr w a g ⟨b, g.2⟩, toMat_one])
    (fun k => ((smooth_approximateSolution h.clean ((red ((p : R[X]) ^ k)).comp C) (red_p k)).comp (Ot.mat _)).congr fun g => by rw [hC]; exact map_toMat ..) (h.q ▸ ha) he sp
    (fun g => toMat (C ∘ P.t) (y g)) (fun v => toMat (C ∘ P.t) (j v)) ((h.sm.comp (toMatLin (C ∘ P.t))).congr fun g => by rw [hC, map_sub]; rfl)
    (fun g => by rw [RingHom.mapMatrix_apply, map_toMat, val_t, vy, hr]) (fun v => by rw [RingHom.mapMatrix_apply, map_toMat, j2, toMat_one])
    (fun g k => by rw [← toMat_orderMul]; exact dvdMatrix_sub_iff_reduction_eq.2 ((h.mul g k).mat _)) (fun v g m => by rw [hC, ← toMat_orderMul, ← toMat_orderMul]; exact dvdMatrix_sub_iff_reduction_eq.2 ((j4 v g m).mat _))
    (Set.forall_mem_image.2 fun g m => (h.im g m).imp fun _ k => ⟨k.1, by rw [RingHom.mapMatrix_apply, map_toMat]; exact dvdMatrix_sub_iff_reduction_eq.2 (k.2.mat _)⟩)
    (fun g i k => Ideal.map_mono (le_maximalIdeal ne) (by have := cg_iff.1 ((cy g).mat (C ∘ P.t)) i k; rwa [← hC] at this)) j3
  let t : Fin n → PowerSeries R := PowerSeries.C ∘ P.t
  have sC (z : Mat n R) : (z.map C).map ser = z.map PowerSeries.C := Matrix.ext fun _ _ => coe_C _
  have st (z) : ser.mapMatrix (toMat (C ∘ P.t) z) = toMat t (z.map ser) := (map_toMat ..).trans (congrArg (toMat · _) (funext fun _ => coe_C _))
  have mx {f : PowerSeries R} : f ∈ maximalIdeal _ ↔ f.constantCoeff ∈ maximalIdeal R := PowerSeries.isUnit_iff_constantCoeff.not
  have mC : maximalIdeal R ≤ (maximalIdeal (PowerSeries R)).comap PowerSeries.C := fun r m => mx.2 m
  obtain ⟨𝔄, m𝔄⟩ : ∃ 𝔄 : Ideal (PowerSeries R), ∀ {f}, f ∈ 𝔄 ↔ ∀ l, f.coeff l ∈ 𝔞 :=
    ⟨RingHom.ker (PowerSeries.map (Ideal.Quotient.mk 𝔞)), by simp [PowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem]⟩
  have aC : 𝔞 ≤ 𝔄.comap PowerSeries.C := fun r m => m𝔄.2 fun l => by rw [PowerSeries.coeff_C]; split_ifs <;> simp [m]
  have up' {I : Ideal R} {J : Ideal (PowerSeries R)} (l : I ≤ J.comap PowerSeries.C) : I.map C ≤ J.comap ser := Ideal.map_le_iff_le_comap.2 fun r m => by simpa using l m
  have le : 𝔄 ≤ maximalIdeal _ := fun f m => mx.2 (le_maximalIdeal ne (by simpa using m𝔄.1 m 0))
  have pe : (p : PowerSeries R) ^ e ∈ 𝔄 := by simpa using aC op
  have reg (j) : t j ∈ nonZeroDivisors _ := MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff
    ((dv j).elim fun _ e => (mul_mem_nonZeroDivisors.1 (e ▸ pow_mem flat d)).1)
  have inj := toMat_injective t reg
  have div {x z} (h : DividesMatrix ((p : PowerSeries R) ^ (d + e)) (x - ser.mapMatrix (toMat (C ∘ P.t) z))) : ∃ y, x = toMat t y ∧ MatCongruent 𝔄 y (z.map ser) := by
    obtain ⟨u, k⟩ := h
    choose b hb using fun i k => _root_.map_dvd PowerSeries.C (dw i k)
    simp only [map_pow, map_natCast, map_wt] at hb
    refine ⟨z.map ser + .of fun i k => b i k * u i k * (p : PowerSeries R) ^ e, Matrix.ext fun i l => ?_, cg_iff.2 fun i k => by simpa using 𝔄.mul_mem_left _ pe⟩
    simp only [eq_add_of_sub_eq k, st, Matrix.add_apply, Matrix.smul_apply, toMat_apply, Matrix.of_apply, smul_eq_mul, pow_add, hb i l, t]; ring
  choose z ez cz using fun g => div (near g)
  obtain rfl : x = _ := funext ez
  replace cz (g) : MatCongruent 𝔄 (z g) ((P.x g).map PowerSeries.C) := sC _ ▸ (cz g).trans ((cy g).map ser (up' aC))
  have sep {m g g'} (e : (red ((p : PowerSeries R) ^ m)).mapMatrix (toMat t (z g)) = (red _).mapMatrix (toMat t (z g'))) (i k) :
      toMat t (z g) i k - toMat t (z g') i k ∈ maximalIdeal _ ^ m := Ideal.mem_of_dvd _ (dividesMatrix_iff.1 (dvdMatrix_sub_iff_reduction_eq.2 e) i k) (Ideal.pow_mem_pow p_mem_series m)
  have cst (r : R) : HasVal p (.C r) r := fun m => ⟨C r, eval_C, by simp⟩
  obtain ⟨T, Q, deep, pt, Qt, Qy, Qη, Qδ⟩ := exists_point (t := t) (S := T) (fun j => mC (rep.t_mem j)) p_mem_series reg h.clean.base.f1 A z
    (fun g => .trans ((cz g).map (.id _) le) (by simpa using ((cg_iff (y := 1)).2 (rep.x_mem g g.2)).map _ mC)) (fun g k => inj ((mul g k).trans (toMat_orderMul ..).symm))
    (fun i k => isCont_self_iff.2 fun m g => ((sm m).isLocallyConstant.eventually_eq g).mono fun _ e => sep e i k)
    (fun g u => inj (Matrix.ext fun i k => sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal _) fun m => sep (by simpa only [one_mul] using (sm m).unr u 1) i k)))
    (fun v g i => .C (P.δ v.place g i)) (fun v w g m i => by rw [rep.tors _ w g ⟨m.1, g.2⟩ m.2, map_one]) (fun v w => by
      obtain ⟨_, nj, ej⟩ := fr ⟨v, mem_wildLev.2 w⟩
      obtain ⟨k, rfl, ck⟩ := div nj
      refine ⟨triangularAlgebraMul t k ((P.j v.place).map PowerSeries.C), ((MatCongruent.trans (ck.mono le) ((j1 _).map ser (up' mC))).mul
        (((cg_iff (y := 1)).2 (rep.j_mem _ w)).map _ mC) t).trans ?_, fun g m => ?_⟩
      · rw [Matrix.map_one _ (map_zero _) (map_one _), orderMul_one, MatCongruent, flags, path_map, path_map, path_map, (Ideal.Quotient.eq (y := 1)).2 (mx.2 (by simp))]; rfl
      obtain ⟨b, tr, e, d⟩ := rep.flag _ w g g.2
      have : triangularAlgebraMul t (z g) k = triangularAlgebraMul t k ((P.x g).map PowerSeries.C) := inj (by rw [toMat_orderMul, toMat_orderMul, ej g m, hC, st, sC])
      refine ⟨b.map PowerSeries.C, tri_map tr _, ?_, fun i => congrArg PowerSeries.C (d m i)⟩
      rw [← orderMul_assoc, this, orderMul_assoc, orderMul_assoc, ← map_orderMul, ← map_orderMul, e, show g.1 • v.place = v.place from m])
    (fun f => f ∈ 𝔄 ∧ HasVal p f 0) ⟨zero_mem _, by simpa using cst 0⟩ (fun _ h => le h.1)
    fun w m => (ch w m).imp_right (.imp fun η h => ⟨h.1, fun i => (h.2 i).imp_left fun d => 𝔄.mem_of_dvd ((pow_dvd_pow _ le_add_self).trans d) pe⟩)
  have key (c) : (pointData Q).co c - .C ((P.dat F).co c) ∈ 𝔄 ∧ HasVal p ((pointData Q).co c) ((P.dat F).co c) := by
    obtain (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩ := c <;> simp only [RankInduction₂.Dat.co, RankInduction₂.Par.co, pointData, Rep.dat]
    · simpa using cst 0
    · simpa [Qδ v v.2 g g.2] using cst (P.δ v.1.place g.1 i - 1)
    · simpa using Qη v i
    rw [GPt.mat, Qt, Qy]
    refine ⟨Ideal.Quotient.eq.1 ?_, hr _ ▸ cv _ _⟩
    have := (cz (frob v.1)).mat t
    rw [← map_toMat, MatCongruent] at this
    simp only [← coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, map_sub, map_one] at this ⊢
    rw [this]
  refine ⟨A, h.clean, T, Q, deep, pt, congrFun Qt, fun g i k => m𝔄.1 (Qy g ▸ cg_iff.1 (cz g) i k), fun c l => by simpa using m𝔄.1 (key c).1 (l + 1), fun c m => ?_⟩
  obtain ⟨q, v, u, e⟩ := (key c).2 m
  filter_upwards [eventually_gt_atTop q.natDegree] with N lt
  rw [← v, coe_evalRingHom, eval_eq_sum_range' lt, ← Finset.sum_sub_distrib, eq_add_of_sub_eq e, ← map_natCast PowerSeries.C, ← map_pow]
  refine sum_mem fun l _ => Ideal.mem_of_dvd _ ⟨(-1) ^ l * u.coeff l, ?_⟩ (Ideal.pow_mem_pow (p_mem (p := p)) m)
  rw [map_add, PowerSeries.coeff_C_mul, coeToPowerSeries.ringHom_apply, coeff_coe]; ring

theorem main {e : ℕ} {S : K.Lev} (h : IsTuple (wildLev K) P) (op : maximalIdeal R ^ e ≤ 𝔞) (ne : 𝔞 ≠ ⊤) (cl : Clean P 𝔞 A K) (keep) (hS : ∀ w ∈ S, w.IsFixed) :
    Purges keep S.setᶜ (Reached P 𝔞) K := by
  classical
  have := h.finite
  obtain ⟨d, dv⟩ : ∃ d : ℕ, ∏ j, P.t j ∣ (p : R) ^ d := by
    choose d hd using h.t_dvd
    exact ⟨∑ j, d j, by rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => hd j⟩
  have dw (i k) : wt P.t i k ∣ (p : R) ^ d := (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => by split_ifs <;> simp).trans dv
  obtain ⟨c, sp⟩ := h.spans K.K
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (K.q + 3 * (c + d)) + 1 := ⟨_, rfl⟩
  refine (start cl C hS keep (𝔟 := 𝔞.map C ⊓ RingHom.ker val) (red_p (d + (e + a + 1) + a)) (flags (E := E) n R A) ?_ (fun w => uni_unit (path_uni _)) (fun g m w => ?_) fun w m g k => ?_).bind
    cl.fixed le_rfl fun F _ ⟨y, H⟩ => .done (H.reached h.flat ne ha (by omega) (op (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow p_mem _)))
      (fun j => (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans dv) dw fun y => ?_)
  · exact (Set.finite_range fun x : Prop × Bool => path n (X + 1 : R[X]) x.1 x.2).subset (Set.range_subset_iff.2 fun w => ⟨(_, _), rfl⟩)
  · have : g • w ∈ E.P ↔ w ∈ E.P := (E.v.isPrimeSet_prime _).1.smul_mem_iff (K.le m)
    simp only [flags, cl.base.stable.smul_mem_iff m, this]
  · have c1 : MatCongruent (𝔞.map C) ((P.x g).map C) 1 := by simpa using ((cg_iff (y := 1)).2 (cl.dies w m g ⟨k, g.2⟩)).map C Ideal.le_comap_map
    have both {x y : Mat n R[X]} (a : MatCongruent (𝔞.map C) x y) (b : x.map val = y.map val) : MatCongruent (𝔞.map C ⊓ RingHom.ker val) x y :=
      cg_iff.2 fun i k => ⟨cg_iff.1 a i k, (RingHom.sub_mem_ker_iff _).2 (congrFun₂ b i k)⟩
    exact both ((c1.mul (.refl _) _).trans (by simpa using (MatCongruent.refl (flags n R A w)).mul c1.symm (C ∘ P.t))) (by rw [map_orderMul, map_orderMul, val_flags, orderMul_one, one_orderMul])
  · choose b hb using dw
    rw [show (p : R) ^ (c + d) • y = toMatLin P.t ((p : R) ^ c • .of fun i k => b i k * y i k) from Matrix.ext fun i k => by
      change _ * y i k = wt P.t i k * (_ * (b i k * y i k)); rw [pow_add, hb i k]; ring]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ (sp _))
    rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
    exact ⟨⟨g, m.1.1⟩, m.2, rfl⟩

end ArtinAllFields.EF.MC.FlagPathCongruence
