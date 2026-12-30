import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.Rees
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.IwahoriOrder.FilteredRing
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.ReesAlgebra
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

namespace ArthurParameters.Spectator.Order

open RamanujanBound Variety Variety.Mod Function CategoryTheory

noncomputable section

variable {k V V' ι : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {r : ℕ} {j d : ℤ} {M N : (base k r).Mod}
  {F : ℤ → Submodule k V} {F' : ℤ → Submodule k V'} {t : Fin (r + 1) → V → V} {t' : Fin (r + 1) → V' → V'}

variable (k) in
abbrev form (i : Fin (r + 1)) : (base k r).Form := ⟨(1 : ℤ), var k i, var_mem i⟩

theorem var_irr (i : Fin (r + 1)) : var k i ∈ (base k r).irr := base_irr.ge (Ideal.subset_span ⟨i, rfl⟩)

theorem irr_le {I : Ideal (base k r).A} (h : ∀ i, var k i ∈ I) : (base k r).irr ≤ I := base_irr.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 h))

theorem var_smul (i : Fin (r + 1)) {m : M} (h : m ∈ M.deg j) : var k i • m ∈ M.deg (j + 1 : ℤ) := M.smul_mem' (var_mem i) h (Int.add_comm ..)

theorem pow_smul (i : Fin (r + 1)) {m : M} (h : m ∈ M.deg j) : ∀ n : ℕ, var k i ^ n • m ∈ M.deg (j + n : ℤ)
  | 0 => by simpa
  | n + 1 => by rw [pow_succ', mul_smul, Nat.cast_succ, ← add_assoc]; exact var_smul i (pow_smul i h n)

theorem torsion_of_var {m : M} (h : ∀ i : Fin (r + 1), ∃ n : ℕ, var k i ^ n • m = 0) : m ∈ (base k r).torsion M :=
  fun _ ha => irr_le (I := (Ideal.torsionOf _ M m).radical) h ha

theorem good_of_zero (h : ∀ j ≥ d, ∀ m ∈ M.deg j, m = 0) : M.Good d :=
  (good_of_null (M.induction (fun (j : ℤ) _ hm => torsion_of_var fun i => ⟨(d - j).toNat, h _ (by omega) _ (pow_smul i hm _)⟩) fun _ _ => add_mem)).2
    (eq_bot_iff.2 (h d le_rfl))

theorem good_image (f : M ⟶ N) (h : ∀ j ≥ d, ∀ n ∈ N.deg j, ∃ m, f m = n) : (image f).Good d ↔ N.Good d :=
  have : (coker f).Good d := good_of_zero fun j l _ ⟨n, m, e⟩ => e ▸ (Submodule.Quotient.mk_eq_zero _).2 (h j l n m)
  ⟨(good₂ (f := N.incl _) (g := N.toQuot _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) · this),
    (good₁ (f := N.incl _) (g := N.toQuot _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) · this)⟩

theorem exact_image (f : M ⟶ N) : Exact (M.incl f.hom.ker).hom (toImage f).hom := fun m =>
  ⟨fun h => ⟨⟨m, congr(($h).1)⟩, rfl⟩, fun ⟨x, e⟩ => Subtype.ext (e ▸ x.2)⟩

theorem good_of_high (f : M ⟶ N) (inj : ∀ j ≥ d, ∀ m ∈ M.deg j, f m = 0 → m = 0) (h : ∀ j ≥ d, ∀ n ∈ N.deg j, ∃ m, f m = n) (g : N.Good d) : M.Good d :=
  good₂ Subtype.val_injective (exact_image f) (toImage_surjective f) (good_of_zero fun j l m hm => Subtype.ext (inj j l m hm m.2)) ((good_image f h).2 g)

theorem good_of_var (i : Fin (r + 1)) (inj : ∀ j ≥ d, ∀ m ∈ M.deg j, var k i • m = 0 → m = 0)
    (surj : ∀ j ≥ d, ∀ n ∈ M.deg (j + 1 : ℤ), ∃ m ∈ M.deg j, var k i • m = n) : M.Good d := by
  let φ := LocalizedModule.mkLinearMap (.powers (var k i)) M
  refine good_of_high (M.toAway (form k i)) (fun j l m h z => ?_) (fun j l x h => ?_) (good_of_chart (Ideal.le_radical (var_irr i))
    ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units φ ⟨_, Submonoid.mem_powers (var k i)⟩)))
  · obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers (var k i)) φ).1 z
    change var k i ^ n • m = 0 at e
    induction n with
    | zero => simpa using e
    | succ n ih => exact ih (inj _ (by omega) _ (pow_smul i h n) (by rwa [smul_smul, ← pow_succ']))
  obtain ⟨n, m, hm, e⟩ := (M.eventually_away _ h).exists
  replace hm : m ∈ M.deg (j + n : ℤ) := M.mem_of_eq hm (show j + n • (1 : ℤ) = _ by simp)
  induction n generalizing m with
  | zero => exact ⟨m, by simpa using e⟩
  | succ n ih =>
    obtain ⟨m, hm', rfl⟩ := surj (j + n) (by omega) m (M.mem_of_eq hm (Int.add_assoc j n 1).symm)
    rw [map_smul, pow_succ', mul_smul] at e
    exact ih m (IsLocalizedModule.smul_injective φ ⟨_, Submonoid.mem_powers (var k i)⟩ e) hm'

namespace IsRees

variable (R : IsRees M F t) (R' : IsRees N F' t') {m n : M}

theorem mem (h : m ∈ M.deg j) : R.hom m ∈ F j := (R.bijOn j).1 h
theorem eq (hm : m ∈ M.deg j) (hn : n ∈ M.deg j) (e : R.hom m = R.hom n) : m = n := (R.bijOn j).injOn hm hn e
theorem eq_zero (h : m ∈ M.deg j) (e : R.hom m = 0) : m = 0 := R.eq h (zero_mem _) (by simpa)
theorem lift {v} (h : v ∈ F j) : ∃ m ∈ M.deg j, R.hom m = v := (R.bijOn j).surjOn h

def equiv (j : ℤ) : M.deg j ≃ₗ[k] F j := .ofBijective (R.hom.restrict fun _ => R.mem) (R.bijOn j).bijective

theorem exists_hom (f : V →ₗ[k] V') (h : ∀ j, ∀ v ∈ F j, f v ∈ F' j) (e : ∀ i v, f (t i v) = t' i (f v)) : ∃ u : M ⟶ N, ∀ m, R'.hom (u m) = f (R.hom m) := by
  obtain ⟨u, hu⟩ : ∃ u : ∀ j : ℤ, M.deg j →+ N.deg j, ∀ j m, R'.hom (u j m) = f (R.hom m) :=
    ⟨fun j => ((R'.equiv j).symm.toLinearMap ∘ₗ f.restrict (h j) ∘ₗ (R.equiv j).toLinearMap).toAddMonoidHom,
      fun j m => congrArg Subtype.val ((R'.equiv j).apply_symm_apply (f.restrict (h j) (R.equiv j m)))⟩
  have key (a : (base k r).A) : ∀ m n, R'.hom n = f (R.hom m) → R'.hom (a • n) = f (R.hom (a • m)) := by
    induction a using var_induction with
    | const c => simp +contextual
    | add _ _ a b => exact fun m n h => by simp [add_smul, a m n h, b m n h]
    | mul _ i a => exact fun m n h => by rw [mul_smul, mul_smul]; exact a _ _ (by rw [R.smul, R'.smul, h, e])
  exact ⟨homOfParts u fun i j a ha m => R'.eq (u _ _).2 (N.smul_mem ha (u j m).2) ((hu ..).trans (key a _ _ (hu ..)).symm),
    M.induction (fun j m hm => (congrArg _ (homOfParts_apply _ _ hm)).trans (hu ..)) (by simp +contextual)⟩

include R

theorem exists_iso (R' : IsRees N F t) : ∃ u : M ⟶ N, Bijective u.hom := (R.exists_hom R' .id (fun _ _ => id) fun _ _ => rfl).imp fun u e =>
  ⟨(injective_iff u).2 fun _ m h z => R.eq_zero h ((e m).symm.trans (by simp [z])),
    (surjective_iff u).2 fun _ _ h => let ⟨m, a, b⟩ := R.lift (R'.mem h); ⟨m, R'.eq (u.map_mem a) h ((e m).trans b)⟩⟩

theorem slice (i) (inj : ∀ v, t i v = 0 → v = 0) (h : ∀ j ≥ d, (coker (M.mul (form k i))).Good j) : M.Good d :=
  IsSlice.good (s := form k i) (q := toQuot _ (M.mul (form k i)).hom.range)
    ⟨(injective_iff _).2 fun _ m h z => R.eq_zero h (inj _ ((R.smul i m).symm.trans ((congrArg R.hom z).trans (map_zero _)))),
      LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩ (Ideal.le_radical (var_irr i)) fun n => h (d + n • 1) (by simp)

theorem mk_eq_zero (i) (h : m ∈ M.deg (j + 1 : ℤ)) : (M.mul (form k i)).hom.range.mkQ m = 0 ↔ ∃ v ∈ F j, t i v = R.hom m := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun e => ?_, fun ⟨v, a, e⟩ => ?_⟩
  · obtain ⟨n, a, rfl⟩ := exists_preimage (M.mul (form k i)) (g := j) h e
    exact ⟨_, R.mem a, (R.smul ..).symm⟩
  obtain ⟨n, b, rfl⟩ := R.lift a
  exact ⟨n, R.eq (var_smul i b) h ((R.smul ..).trans e)⟩

end IsRees

def Reg (F : ℤ → Submodule k V) (t : Fin (r + 1) → V → V) (d : ℤ) : Prop := ∃ (M : (base k r).Mod) (_ : IsRees M F t), ∀ j ≥ d, M.Good j

namespace Reg

theorem good (h : Reg F t d) (R : IsRees M F t) (l : d ≤ j) : M.Good j :=
  let ⟨_, R', h⟩ := h; let ⟨u, b⟩ := R.exists_iso R'; (good_congr u b).2 (h j l)

theorem twist (h : Reg F t d) : Reg (fun j => F (j + d)) t 0 :=
  let ⟨M, R, h⟩ := h; ⟨M.twist d, ⟨R.hom, fun j => R.bijOn (j + d), R.smul⟩, fun j _ => good_twist.2 (h (j + d) (by omega))⟩

theorem pi [Finite ι] {F : ι → ℤ → Submodule k V} {t : ι → Fin (r + 1) → V → V} (h : ∀ a, Reg (F a) (t a) d) :
    Reg (fun j => .pi .univ (F · j)) (fun i v a => t a i (v a)) d := by
  choose M R h using h
  refine ⟨.pi M, ⟨.piMap fun a => (R a).hom, fun j => ⟨fun m h a t => (R a).mem (h a t),
    fun m h n h' e => funext fun a => (R a).eq (h a trivial) (h' a trivial) (congrFun e a), fun v h => ?_⟩, fun i m => funext fun a => (R a).smul ..⟩,
    fun j l => good_pi.2 (h · j l)⟩
  choose m a b using fun a => (R a).lift (h a trivial)
  exact ⟨m, fun i _ => a i, funext b⟩

theorem ker (h : Reg F t d) (h' : Reg F' t' d) (f : V →ₗ[k] V') (mem : ∀ j, ∀ v ∈ F j, f v ∈ F' j) (comm : ∀ i v, f (t i v) = t' i (f v))
    (surj : ∀ j ≥ d, F' j ≤ (F j).map f) : Reg (F · ⊓ f.ker) t d := by
  obtain ⟨M, R, h⟩ := h
  obtain ⟨N, R', h'⟩ := h'
  obtain ⟨u, e⟩ := R.exists_hom R' f mem comm
  refine ⟨Mod.ker u, ⟨R.hom ∘ₗ u.hom.ker.subtype.restrictScalars k, fun j => ⟨fun m h => ⟨R.mem h, (e m).symm.trans (by simp)⟩,
    fun m a n b e => Subtype.ext (R.eq a b e), fun v ⟨h, z⟩ => ?_⟩, fun i m => R.smul ..⟩, fun j l =>
    good₁ Subtype.val_injective (exact_image u) (toImage_surjective u) (h j l) ((good_image u fun i _ n hn => ?_).2 (h' j l))⟩
  · obtain ⟨m, a, rfl⟩ := R.lift h
    exact ⟨⟨m, R'.eq_zero (u.map_mem a) ((e m).trans z)⟩, a, rfl⟩
  obtain ⟨v, a, b⟩ := surj i (by omega) (R'.mem hn)
  obtain ⟨m, hm, rfl⟩ := R.lift a
  exact ⟨m, R'.eq (u.map_mem hm) hn ((e m).trans b)⟩

end Reg

end

end Order

open RamanujanBound Variety Variety.Mod Function _root_.ArthurParameters.Spectator.Order

variable {k O O' : Type} [Field k] [CommRing O] [Algebra k O] [CommRing O'] [Algebra k O'] {r c d j : ℕ} {F : Filt k O} {t : Fin (r + 1) → O}

def Filt.Reg (F : Filt k O) (t : Fin (r + 1) → O) (d : ℕ) : Prop := Order.Reg F.int (t · * ·) d

noncomputable abbrev Filt.toFAlg (F : Filt k O) (h : ∀ i, t i ∈ F 1) : FAlg k r := { A := O, F := F.int, t, mem := h, comm _ _ := mul_comm .. }

noncomputable def Filt.rees (F : Filt k O) (h : ∀ i, t i ∈ F 1) : Rees (F.toFAlg h).alg F.int t := ⟨(F.toFAlg h).val, (F.toFAlg h).bijOn, (F.toFAlg h).val_coord⟩

theorem Steady.reg {i} (h : Steady F (t i) c) (mem : ∀ i, t i ∈ F 1) (one : t 0 = 1) (l : c ≤ d) : F.Reg t d := by
  obtain ⟨M, ⟨R⟩⟩ : ∃ M : (base k r).Mod, Nonempty (IsRees M F.int (t · * ·)) := ⟨_, ⟨(F.toFAlg mem).isRees⟩⟩
  have key {j : ℤ} {m} (h : m ∈ M.deg (j + 1 : ℤ)) : (M.mul (form k 0)).hom.range.mkQ m = 0 ↔ R.hom m ∈ F.int j := (R.mk_eq_zero 0 h).trans (by simp [one])
  refine ⟨M, R, fun _ _ => R.slice 0 (by simp [one]) fun _ _ => good_of_var i ?_ ?_⟩ <;> rintro j l _ ⟨m, hm, rfl⟩ <;> lift j to ℕ using by omega
  · exact fun z => (key hm).2 (h.1 j (by omega) _ (R.mem (j := j + 1) hm) (R.smul i m ▸ (key (var_smul i (j := j + 1) (M := M) hm)).1 z))
  obtain ⟨g, a, b⟩ := h.2 (j + 1) (by omega) _ (R.mem (j := j + 1 + 1) hm)
  obtain ⟨n, hn, rfl⟩ := R.lift (j := j + 1) a
  exact ⟨_, ⟨n, hn, rfl⟩, (sub_eq_zero.1 ((key (j := j + 1) (Submodule.sub_mem _ hm (var_smul i hn))).2 (by rwa [map_sub, R.smul]))).symm⟩

theorem Filt.Reg.of_quot {F' : Filt k O'} {π : O →ₐ[k] O'} (h : F'.Reg (π ∘ t) d) (mem : ∀ i, t i ∈ F 1) (i) (inj : Injective (t i * ·))
    (ker : ∀ f, π f = 0 ↔ t i ∣ f) (cancel : ∀ j f, t i * f ∈ F (j + 1) → f ∈ F j) (maps : ∀ j, ∀ f ∈ F j, π f ∈ F' j)
    (surj : ∀ j ≥ d, F' j ≤ F.map π j) : F.Reg t d := by
  obtain ⟨M, ⟨R⟩⟩ : ∃ M : (base k r).Mod, Nonempty (IsRees M F.int (t · * ·)) := ⟨_, ⟨(F.toFAlg mem).isRees⟩⟩
  obtain ⟨N, R', h⟩ := h
  obtain ⟨u, e⟩ := R.exists_hom R' π.toLinearMap (Filt.int_maps _ maps) (by simp)
  refine ⟨M, R, fun _ _ => R.slice i (fun _ z => inj (by simpa)) fun n _ => good_of_high (N := N.twist (1 : ℤ))
    (desc (M := M.twist (1 : ℤ)) (N := N.twist (1 : ℤ)) ⟨u.hom, u.map_mem⟩ _ ?_) ?_ ?_ (good_twist.2 (h (n + 1) (by omega)))⟩
  · rintro _ ⟨m, rfl⟩
    change u (var k i • m) = 0
    exact M.induction (fun _ m hm => R'.eq_zero (u.map_mem (var_smul i hm)) (by rw [e, R.smul]; exact (ker _).2 (by simp))) (by simp +contextual) m
  · rintro j l _ ⟨m, hm, rfl⟩ (z : u m = 0)
    lift j to ℕ using by omega
    obtain ⟨f, hf⟩ := (ker (R.hom m)).1 ((e m).symm.trans (by simp [z]))
    exact (R.mk_eq_zero i hm).2 ⟨f, cancel j f (hf ▸ R.mem (j := j + 1) hm), hf.symm⟩
  intro j l x hx
  lift j to ℕ using by omega
  obtain ⟨v, a, b⟩ := surj (j + 1) (by omega) (R'.mem (j := j + 1) hx)
  obtain ⟨m, hm, rfl⟩ := R.lift (j := j + 1) a
  exact ⟨Submodule.Quotient.mk m, R'.eq (u.map_mem hm) hx ((e m).trans b)⟩

theorem Filt.Reg.saturated (h : F.Reg t d) (one : t 0 = 1) (l : d ≤ j) {f : O} (H : ∀ i, t i ^ c * f ∈ F (j + c)) : f ∈ F j := by
  obtain ⟨M, R, h⟩ := h
  choose m hm e using fun i => R.lift (j := (j + c : ℕ)) (H i)
  have pow (i m) (n : ℕ) : R.hom (var k i ^ n • m) = t i ^ n * R.hom m := by induction n <;> simp [pow_succ', mul_smul, R.smul, mul_assoc, *]
  obtain ⟨b, hb⟩ := exists_glue (X := base k r) (var k · ^ c) (irr_le fun i => ⟨c, Ideal.subset_span ⟨i, rfl⟩⟩) (fun i => M.toH (m i)) fun i n => by
    rw [← map_smul, ← map_smul, R.eq (pow_smul i (hm n) c) (pow_smul n (hm i) c) (by rw [pow, pow, e, e, mul_left_comm])]
  obtain ⟨x, hx, E⟩ := (h j (by omega)).exists ((M.H 0).proj_mem _ b)
  have := (M.H 0).proj_add_smul (g := (c : ℤ)) (a := var k 0 ^ c) (by simpa using pow_smul (M := (base k r).O) (j := 0) 0 (base k r).one_mem c) (j : ℤ) b
  rw [hb, ← E, ← map_smul, proj_of_mem _ (M.toH.map_mem (M.mem_of_eq (hm 0) (Int.add_comm j c)))] at this
  have := congr(R.hom $((h (j + c) (by omega)).bijOn.injOn (hm 0) (pow_smul 0 hx c) this))
  simp only [pow, e, one, one_pow, one_mul] at this
  exact this ▸ R.mem hx

end ArthurParameters.Spectator
