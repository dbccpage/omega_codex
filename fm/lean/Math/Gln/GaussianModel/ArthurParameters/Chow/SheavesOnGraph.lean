import Gln.GaussianModel.ArthurParameters.Chow.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory
variable {k : Type} [Field k] [IsAlgClosed k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {B : Type*} [AddCommGroup B]

theorem isAdditive_push (f : Map W X) [f.Linear] {S T} {l : X.Mod → B} (h : IsAdditive T l) (m : MapsTo f.pt S T) (dim : ∀ w ∈ S, (f.pt w).dim = w.dim) :
    IsAdditive S fun V => l (f.push (V.H 0)) := ⟨fun n => h.null (push_H_on f (.of_null n) (mapsTo_empty _ ∅) 0).null, fun {U V W} u v o i e s => by
  have E := ShortExact.of_exact (f := u.hom) (g := v.hom) i e s
  have a := o.of_injective u i
  refine h.of_exactOn (push_H_on f o m 0) (f.pushMap (Mod.mapH u 0)) (f.pushMap (Mod.mapH v 0)) (.of_injective (f.pushMap_injective E.injective))
    (.of_exact (f.pushMap_exact (E.exact₂ 0))) ((Mod.surjOn_iff _).2 fun x _ c => ?_)
  exact ((Mod.notMem_supp _).1 (a.1.notMem_supp_push_of_dim f (x := x) (i := 1) fun y h e => by rw [← e, dim y (a.2 h)]; omega) (f.pushMap (E.delta 0) c)).imp
    fun s z => ⟨z.1, (f.pushMap_exact (u := Mod.mapH v 0) (v := E.delta 0) (E.exact₃ 0) _).1 ((map_smul ..).trans z.2)⟩⟩

theorem exists_isoOn_push (f : Map W X) [f.Linear] (K : Ideal W.A) [W.Homog K] (I : Ideal X.A) [X.Homog I] (le : ∀ a ∈ I, f.ring a ∈ K)
    (inj : ∀ a : X.Form, (∀ t ∈ W.irr, ∃ n : ℕ, t ^ n * f.ring a.val ∈ K) → ∀ x : X.Point, IsMax x → I ≤ x.ideal → ∃ r ∉ x.ideal, r * a.val ∈ I)
    (one : InjOn f.pt {w ∈ W.zeros K | IsMax w}) (ratio : ∀ w ∈ W.zeros K, IsMax w → ∀ d : W.Form, d.val ∉ w.ideal → ∀ a ∈ W.deg d.deg,
      ∃ β : X.Form, β.val ∉ (f.pt w).ideal ∧ ∃ α ∈ X.deg β.deg, f.ring β.val * a - f.ring α * d.val ∈ K) :
    ∃ u : X.O.quot I ⟶ f.push ((W.O.quot K).H 0), X.IsoOn univ u.hom := by
  obtain ⟨ι, hι⟩ : ∃ ι : W.A →ₗ[W.A] (W.O.quot K).H 0, ∀ a, ι a = W.toH _ (Submodule.mkQ K a) := ⟨W.toH _ ∘ₗ Submodule.mkQ K, fun _ => rfl⟩
  have ann {a} (m : a ∈ K) (c : (W.O.quot K).H 0) : a • c = 0 :=
    smul_H_eq_zero (by rintro ⟨b⟩; exact (Submodule.Quotient.mk_eq_zero K).2 (K.mul_mem_right b m)) c
  have zero {a} (m : a ∈ K) : ι a = 0 := by simpa only [← map_smul, smul_eq_mul, mul_one] using ann m (ι 1)
  obtain ⟨u, val⟩ : ∃ u : X.O.quot I ⟶ f.push ((W.O.quot K).H 0), ∀ a, f.fromPush _ (u (Submodule.mkQ I a)) = ι (f.ring a) := by
    let l : X.A →ₛₗ[f.ring] (W.O.quot K).H 0 := ι.comp f.ring.toSemilinearMap
    exact (f.exists_pushLift ((W.O.quot K).H 0) (X.O.quot I) (Submodule.liftQ I l fun a m => zero (le a m)) (by
      rintro g _ ⟨a, m, rfl⟩; exact mem_of_eq_of_mem (hι (f.ring a)) ((W.O.quot K).toH.map_mem ⟨_, f.map_mem m, rfl⟩))).imp fun _ h a => h _
  have kill (x : X.Point) (max : IsMax x) (t : W.Form) (c : (W.O.quot K).H 0) (off : ∀ w ∈ W.zeros K, IsMax w → f.pt w = x → t.val ∉ w.ideal) (z : t.val • c = 0) :
      ∃ b : X.Form, b.val ∉ x.ideal ∧ f.ring b.val • c = 0 := by
    obtain ⟨b, -, no, sub⟩ := exists_chart (x := x) (f.isClosedMap _ (isClosed_zeros (K ⊔ .span {t.val}))).isOpen_compl fun ⟨v, l, e⟩ =>
      have ⟨w, a, c⟩ := v.exists_isMax
      off w (fun _ m => a (l (Ideal.mem_sup_left m))) c (max.eq_of_ge (e.ge.trans (f.pt_mono a))) (a (l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    obtain ⟨N, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span {f.ring b.val} * W.irr) (J := K ⊔ .span {t.val})
      ((zeros_subset_iff (J := .span {f.ring b.val})).1 fun w l =>
        (Ideal.span_singleton_le_iff_mem w.ideal).2 ((f.mem_pt b.mem).1 (by_contra fun n => sub n ⟨w, l, rfl⟩))) (IsNoetherian.noetherian _)
    refine ⟨b ^ N, mt (x.isPrime.mem_of_pow_mem N) no, (W.torsion_H (W.O.quot K)).le fun a m => ⟨N, ?_⟩⟩
    rw [Form.val_pow, map_pow, smul_smul, ← mul_pow, mul_comm]
    exact sup_le (c := Ideal.torsionOf W.A _ c) (fun _ m => ann m c) ((Ideal.span_singleton_le_iff_mem _).2 z)
      (h (Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m) N))
  refine ⟨u, fun x h => ⟨Mod.injOn_of_deg u ?_ x h, Mod.surjOn_of_deg u ?_ x h⟩⟩
  · rintro y - g _ ⟨a, m, rfl⟩ z
    obtain ⟨x, l, c⟩ := y.exists_isMax
    suffices ∃ r ∉ x.ideal, r * a ∈ I from this.imp fun r h => ⟨mt (@l r) h.1, (Submodule.Quotient.mk_eq_zero I).2 h.2⟩
    by_cases le : I ≤ x.ideal
    swap; exact (SetLike.not_le_iff_exists.1 le).imp fun r h => ⟨h.2, I.mul_mem_right _ h.1⟩
    have := toH_eq_zero.1 ((hι _).symm.trans ((val a).symm.trans ((congrArg (f.fromPush _) z).trans (map_zero _))))
    exact inj ⟨g, a, m⟩ (fun t irr => (this t irr).imp fun _ => (Submodule.Quotient.mk_eq_zero K).1) x c le
  rintro y - g c m
  obtain ⟨x, l, max⟩ := y.exists_isMax
  suffices ∃ b : X.Form, b.val ∉ x.ideal ∧ ∃ a ∈ X.deg (b.deg + g), ι (f.ring a) = f.ring b.val • f.fromPush _ c by
    obtain ⟨b, no, a, d, e⟩ := this
    exact ⟨b.val, mt (@l _) no, Submodule.mkQ I a, f.push_eq (u.map_mem ⟨a, d, rfl⟩) (Mod.smul_mem _ b.mem m) ((val a).trans (e.trans (map_smulₛₗ ..).symm))⟩
  have d := f.fromPush_mem m
  generalize f.fromPush _ c = c at d
  by_cases ex : ∃ w ∈ W.zeros K, IsMax w ∧ f.pt w = x
  swap
  · obtain ⟨b, no, z⟩ := kill x max ⟨0, 0, zero_mem _⟩ c (fun w a b e _ => ex ⟨w, a, b, e⟩) (zero_smul ..)
    exact ⟨b, no, 0, zero_mem _, by rw [z, map_zero, map_zero]⟩
  obtain ⟨w, z, cl, rfl⟩ := ex
  obtain ⟨t, irr, nt⟩ := w.exists_form
  obtain ⟨n, _, ⟨a, da, rfl⟩, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (Ideal.le_radical irr) d
  have e : ι a = t.val ^ n • c := (hι a).trans e
  obtain ⟨r, p, nr, np, deg⟩ := exists_forms_deg (f.pt w) g
  have no : (t ^ n * f.form r).val ∉ w.ideal := w.isPrime.mul_notMem (mt (w.isPrime.mem_of_pow_mem n) nt) (mt (f.mem_pt r.mem).2 nr)
  obtain ⟨β, nβ, α, dα, h⟩ := ratio w z cl _ no (f.ring p.val * a) (W.mul_mem (f.map_mem p.mem) da (by simp [deg]; abel))
  obtain ⟨b, nb, h⟩ := kill _ max (t ^ n) (f.ring (β.val * p.val) • c - ι (f.ring (α * r.val)))
    (fun v a b e => one ⟨a, b⟩ ⟨z, cl⟩ e ▸ mt (w.isPrime.mem_of_pow_mem n) nt) (by
      rw [smul_sub, smul_comm, Form.val_pow, ← e, ← map_smul, ← map_smul, ← map_sub]
      exact zero (by convert h using 1; simp only [smul_eq_mul, map_mul, Form.val_mul, Form.val_pow, Map.form_val]; ring))
  refine ⟨b * (β * p), (f.pt w).isPrime.mul_notMem nb ((f.pt w).isPrime.mul_notMem nβ np), b.val * (α * r.val),
    X.mul_mem b.mem (X.mul_mem dα r.mem rfl) (by simp only [Form.deg_mul, deg]; abel), ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← map_mul, ← map_smul, smul_eq_mul, ← map_mul] at h
  exact h.symm

theorem exists_factor [Module ℂ B] {S} {f : Y.Point → X.Point} (m : IsMap S f) (detect : ∀ z ∈ on S, degree z = 0 → z ∈ rat S) {l : (Y.prod X).Mod → B}
    (h : IsAdditive (graph S f) l) : ∃ φ : (Y.G → ℂ) →ₗ[ℂ] B, ∀ V : (Y.prod X).Mod, V.IsCoherentSupportedIn (graph S f) → φ (((Y.fst X).push (V.H 0)).euler ·) = l V := by
  have up := m.isUpperSet_graph
  obtain ⟨Λ, add, val⟩ : ∃ Λ : (Y.prod X).Mod → (Y.G → ℂ) × B, IsAdditive (graph S f) Λ ∧ ∀ V, Λ V = (fun g => (((Y.fst X).push (V.H 0)).euler g : ℂ), l V) := by
    have E (g) := (isAdditive_push (Y.fst X) (S := graph S f) (isAdditive_euler univ g) (mapsTo_univ _ _) fun _ a => a.2.dim).map (Int.castAddHom ℂ)
    exact ⟨_, .of_ext (fun _ n => Prod.ext (funext fun g => (E g).null n) (h.null n)) fun _ _ _ o e => Prod.ext (funext fun g => (E g).ext o e) (h.ext o e), fun _ => rfl⟩
  obtain ⟨gen, one⟩ : ∃ gen : Cycle (Y.prod X) →ₗ[ℂ] (Y.G → ℂ) × B, ∀ w, gen (.single w 1) = Λ w.sheaf := ⟨Finsupp.linearCombination ℂ (Λ ·.sheaf), by simp⟩
  let N (d) := (on {w ∈ graph S f | w.dim < d}).map gen
  have lead {d} {V : (Y.prod X).Mod} (o : V.IsCoherentSupportedIn (graph S f ∩ upTo d)) : Λ V ≡ gen (cycle _ d V) [SMOD N d] :=
    additive_eq_cycle ((add.mono inter_subset_left).map (N d).mkQ) (up.inter isUpperSet_upTo) inter_subset_right ((N d).mkQ ∘ₗ gen)
      (fun w _ _ => by rw [LinearMap.comp_apply, one]) (fun w a lt => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, single_on (by exact ⟨a.1, lt⟩) 1, one w⟩) o
  have key (d) : ∀ t ∈ N d, t.1 = 0 → t = 0 := by
    induction d with
    | zero => rintro _ ⟨a, o, rfl⟩ -; rw [show a = 0 by simpa using o, map_zero]
    | succ d ih =>
    rintro _ ⟨a, o, rfl⟩ zero
    obtain ⟨τ, top⟩ : ∃ τ : Module.End ℂ (Cycle (Y.prod X)), ∀ w, τ (.single w 1) = if w.dim = d then .single w 1 else 0 :=
      ⟨Finsupp.linearCombination ℂ fun w => if w.dim = d then .single w 1 else 0, by simp⟩
    have fix {a} (o : a ∈ on {w | w.dim = d}) : τ a = a := on_eq τ .id o fun w (e : _ = d) => by simp [top, e]
    have away {a} (o : a ∈ on {w | w.dim ≠ d}) : τ a = 0 := on_eq τ 0 o fun w (e : _ ≠ d) => by simp [top, e]
    have pure : τ a ∈ on {w ∈ graph S f | w.dim = d} := on_mem τ o fun w h => by
      rw [top]; split_ifs with e; exacts [single_on (by exact ⟨h.1, e⟩) 1, zero_mem _]
    have null := m.lift_rat <| SModEq.zero.2 <| detect _ (direct_on (Y.fst X) (fun _ h => h.1.1) pure) <| Sym.linear_ext fun L => (degree_prod L _).trans <| by
      obtain rfl | ne := eq_or_ne L.length d
      swap; exact number_eq_zero L (direct_on _ (fun w h e => ne (e.trans (h.1.2.dim.trans h.2))) pure)
      obtain ⟨D, e⟩ : ∃ D : (Y.G → ℂ) →ₗ[ℂ] ℂ, ∀ u : Y.G → ℤ, D (u ·) = (L.foldr fwdDiff u 0 : ℤ) := by
        generalize (0 : Y.G) = g
        clear * -
        induction L generalizing g with
        | nil => exact ⟨.proj g, fun _ => rfl⟩
        | cons h L ih => obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (ih (g + h)) (ih g); exact ⟨A - B, by simp [a, b, fwdDiff]⟩
      refine (on_eq (number L ∘ₗ direct (Y.fst X) ∘ₗ τ) (D ∘ₗ .fst ℂ _ B ∘ₗ gen) o fun w h => ?_).trans ((congrArg D zero).trans (map_zero D))
      have o := sheaf_on isUpperSet_upTo (Nat.le_of_lt_succ h.2)
      simp only [LinearMap.comp_apply, one, val, LinearMap.fst_apply]
      rw [e, ← number_cycle L (push_H_on _ o (mapsTo_upTo _) 0), cycle_push _ o, top]
      split_ifs with e
      · rw [cycle_sheaf e]
      · rw [cycle_eq_zero (w.over.on.mono fun _ l => (Point.dim_anti l).trans_lt (lt_of_le_of_ne (Nat.le_of_lt_succ h.2) e))]
    rw [lift_direct (on_mono pure fun _ h => h.1.2), map_zero] at null
    have low := map_rat (N := N d) (gen ∘ₗ τ) null fun w g s t ns nt deg => by
      by_cases e : w.dim = d + 1
      swap
      · have {s : (Y.prod X).Form} (n : s.val ∉ w.ideal) := away (on_mono (div_on n) fun v c (q : v.dim = d) => e (q ▸ Point.dim_covBy c.1))
        simp only [LinearMap.comp_apply, this ns, this nt, SModEq.rfl]
      have {s : (Y.prod X).Form} (n : s.val ∉ w.ideal) : Λ (w.sheaf.twist s.deg) - Λ w.sheaf ≡ (gen ∘ₗ τ) (div w s) [SMOD N d] := by
        rw [add.ext ((sheaf_on up g).twist _) (isExt_coker (w.sheaf.mul s) (smul_injective n)), add_sub_cancel_left, LinearMap.comp_apply,
          fix (on_mono (div_on n) fun _ c => Nat.succ_injective ((Point.dim_covBy c.1).symm.trans e)), div_eq_cycle e]
        exact lead ((coker_on_Ioi w.over.on n).mono (subset_inter (up.Ioi_subset g) (Ioi_subset e.le)))
      exact (this ns).symm.trans (deg ▸ this nt)
    rw [map_zero, SModEq.zero, LinearMap.comp_apply, fix (on_mono pure fun _ => And.right)] at low
    refine ih _ (((N d).sub_mem_iff_left low).1 ⟨_, on_mem (.id - τ) o fun w h => ?_, map_sub gen ..⟩) zero
    rw [LinearMap.sub_apply, top]
    split_ifs with e
    · simp
    · rw [sub_zero]; exact single_on (by exact ⟨h.1, lt_of_le_of_ne (Nat.le_of_lt_succ h.2) e⟩) 1
  let P := N ((Y.prod X).dim + 1)
  obtain ⟨g, e⟩ := (LinearMap.fst ℂ _ B ∘ₗ P.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun t z => Subtype.ext (key _ t.1 t.2 z))
  refine ⟨.snd ℂ _ B ∘ₗ P.subtype ∘ₗ g, fun V o => ?_⟩
  have mem := lead (d := (Y.prod X).dim + 1) (o.mono fun w a => ⟨a, Nat.le_succ_of_le w.dim_le⟩)
  rw [cycle_eq_zero (o.mono fun w _ => Nat.lt_succ_of_le w.dim_le), map_zero, SModEq.zero, val] at mem
  exact congr(($e ⟨_, mem⟩).1.2)

end ArthurParameters.Chow
