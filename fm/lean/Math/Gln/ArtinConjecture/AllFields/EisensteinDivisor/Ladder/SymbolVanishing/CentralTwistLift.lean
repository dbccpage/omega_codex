import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Tangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EisensteinLadder.SymbolVanishing
open ArtinSoluble Gal IsLocalRing Function
open scoped Gal.Pres
variable {p n k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {R B M M' : Type} [CommRing R] [CommRing B] {S : F.Lev}

theorem fin_tors {v : F.Prime} {g} (h : g ∈ Tors v) : IsOfFinOrder (S.toCl g) := by
  have := h.2
  have := (Cl.map inf_le_right (Set.subset_univ _) : v.H →ₜ* S.LevelClassGroup).toMonoidHom.isOfFinOrder this
  erw [Cl.map_cl _ _ (show ↑g ∈ v.D from ⟨h.1, g.2⟩), cl_of_mem g.2] at this
  exact this

theorem lift_zmod {q r : ℕ} [AddCommGroup M] [AddCommGroup M'] (π : M' →+ M) (su : Surjective π) (ex : ∀ x : M', q • x = 0) (ψ : (Fin r → ZMod q) →+ M) :
    ∃ ψ' : _ →+ M', ∀ x, π (ψ' x) = ψ x := by
  let := AddCommGroup.zmodModule ex
  let := AddCommGroup.zmodModule (n := q) (G := M) (su.forall.2 fun x => by rw [← map_nsmul, ex, map_zero])
  obtain ⟨l, e⟩ := Module.projective_lifting_property (π.toZModLinearMap q) (ψ.toZModLinearMap q) su
  exact ⟨l.toAddMonoidHom, LinearMap.congr_fun e⟩

theorem zmod_iff {x : ℤ_[p]} : x.toZModPow k = 0 ↔ (p : ℤ_[p]) ^ k ∣ x := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem uconj_cen {t : Fin n → R} {u k} (h : IsUni u k) {g : El n R} (e : g.y = 1) : unipotentConj t k g = g := by
  rw [unipotentConj, groupMul_assoc, groupLaw_comm_of_mem_adjoin t (g := g) (h := ⟨k, 0⟩) k (by simp [e]) (Algebra.self_mem_adjoin_singleton _ _), ← groupMul_assoc, (h.uinv t).2.1, one_groupMul]

variable (hS : S.Full) (deep : S.IsDeep)
include hS deep

theorem tors_one [CommGroup M] (χ : S.LevelClassGroup →* M) (ex : ∀ x : M, x ^ p ^ k = 1) (t : ∀ v, Wild v → ∀ g ∈ Tors v, χ (S.toCl g) = 1) {c} (h : IsOfFinOrder c) : χ c = 1 := by
  have one {M : Type} [AddCommGroup M] (χ : S.LevelClassGroup →* Multiplicative M) (ex : ∀ x : M, p • x = 0) (t : ∀ v, Wild v → ∀ g ∈ Tors v, χ (S.toCl g) = 1) {c}
      (h : IsOfFinOrder c) : (χ c).toAdd = 0 := by
    have := AddCommGroup.zmodModule ex
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
    exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ArtinAllFields.EisensteinContinuation₃.FamilyConstruction.kills_torsion hS deep (η := fun g => l (χ (S.toCl g)).toAdd)
      (S.mem_homs_iff.2 ⟨l.toAddMonoidHom.toMultiplicative.comp χ, fun _ => rfl⟩) (fun v w g m => by simp [t v w g m]) h
  have (j : ℕ) : ∃ d, IsOfFinOrder d ∧ χ c = χ d ^ p ^ j := by
    induction j with
    | zero => exact ⟨c, h, by simp⟩
    | succ j ih =>
      obtain ⟨d, h, e⟩ := ih
      let H := χ.ker ⊓ CommGroup.torsion _ ⊔ (powMonoidHom p).range
      obtain ⟨a, ⟨z : χ a = 1, o⟩, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ((QuotientGroup.eq_one_iff (N := H) d).1 (one (M := Additive (S.LevelClassGroup ⧸ H)) (QuotientGroup.mk' H)
        ((QuotientGroup.mk'_surjective H).forall.2 fun x => (QuotientGroup.eq_one_iff (x ^ p)).2 (Subgroup.mem_sup_right ⟨x, rfl⟩))
        (fun v w g m => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨t v w g m, fin_tors m⟩)) h))
      exact ⟨b, IsOfFinOrder.of_pow (((CommGroup.torsion S.LevelClassGroup).mul_mem_cancel_left o).1 h) (NeZero.ne p), by simp [e, z, pow_succ', pow_mul]⟩
  exact (this k).elim fun _ h => h.2.trans (ex _)

omit hS deep in
variable (S) in
structure Kind [Monoid M] (x : F.G →* M) : Prop where
  lc : IsLocallyConstant x
  unr : ∀ g ∈ inertiaOff F.G S.set, x g = 1
  tors : ∀ v, Wild v → ∀ g ∈ Tors v, x g = 1

theorem lift_comm [CommGroup M] [CommGroup M'] (π : M' →* M) (su : Surjective π) (ex : ∀ x : M', x ^ p ^ k = 1) {x : F.G →* M} (h : Kind S x) :
    ∃ x', Kind S x' ∧ ∀ g, π (x' g) = x g := by
  have ex' : ∀ x : M, x ^ p ^ k = 1 := su.forall.2 fun x => by rw [← map_pow, ex, map_one]
  obtain ⟨χ, e⟩ : ∃ χ : S.LevelClassGroup →* M, ∀ g, χ (S.toCl g) = x g := ⟨QuotientGroup.lift (clKer F.G S.set) x (sInf_le ⟨h.lc.isOpen_fiber 1,
    Abelianization.commutator_subset_ker x, ⟨k, by simp only [MonoidHom.mem_ker, map_pow, ex', implies_true]⟩, fun w n g m => h.unr g ⟨w, n, m⟩⟩), fun _ => rfl⟩
  obtain ⟨r, ρ, sρ, ker⟩ : ∃ (r : ℕ) (ρ : S.LevelClassGroup →* Multiplicative (Fin r → ℤ_[p])), Surjective ρ ∧ ∀ g, ρ g = 1 → IsOfFinOrder g := ⟨_, Sheet.exists_rank_cl S⟩
  let q := ((PadicInt.toZModPow (p := p) k).toAddMonoidHom.compLeft (Fin r)).toMultiplicative
  have sq : Surjective q := (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k)).comp_left
  have le : (q.comp ρ).ker ≤ χ.ker := fun c z => by
    choose a ea using fun i => (zmod_iff (k := k) (x := (ρ c).toAdd i)).1 (congrFun z i)
    obtain ⟨d, ed⟩ := sρ (.ofAdd a)
    simpa [ex'] using tors_one hS deep χ ex' (by simpa only [e] using h.tors) (ker (c / d ^ p ^ k) (by
      rw [map_div, div_eq_one, map_pow, ed]; exact Multiplicative.toAdd.injective (funext fun i => by simp [ea])))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : _ →* M, ∀ c, ψ (q (ρ c)) = χ c :=
    ⟨(q.comp ρ).liftOfSurjective (sq.comp sρ) ⟨χ, le⟩, (q.comp ρ).liftOfRightInverse_comp_apply _ _ ⟨χ, le⟩⟩
  obtain ⟨l, hl⟩ : ∃ l : _ →* M', ∀ x, π (l x) = ψ x := (lift_zmod (q := p ^ k) π.toAdditive su ex ψ.toAdditiveRight).elim fun l h => ⟨l.toMultiplicativeLeft, h⟩
  have lc : IsLocallyConstant (l.comp (q.comp ρ)) := (IsLocallyConstant.iff_exists_open _).2 fun c =>
    ⟨_, (IsFiniteZpModule.isOpen_range_pow S.LevelClassGroup k).preimage (continuous_div_right' c), ⟨1, by simp⟩, fun d ⟨a, (e : a ^ _ = d / c)⟩ => by rw [← div_eq_one, ← map_div, ← e, map_pow, ex]⟩
  have z {c} (o : IsOfFinOrder c) : l (q (ρ c)) = 1 := by rw [(ρ.isOfFinOrder o).eq_one', map_one, map_one]
  refine ⟨(l.comp (q.comp ρ)).comp S.toCl.toMonoidHom, ⟨lc.comp_continuous S.toCl.continuous, fun g ⟨w, n, m⟩ => z (c := S.toCl g) ?_, fun v _ g m => z (fin_tors m)⟩,
    fun g => (hl _).trans ((hψ _).trans (e g))⟩
  rw [show S.toCl g = 1 from (QuotientGroup.eq_one_iff (N := clKer F.G S.set) g).2 (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w n m)]
  exact .one

theorem lift_monoid [Monoid M] [Monoid M'] (π : M' →* M) (comm : ∀ a b : M', a * b = b * a) (ex : ∀ x : M', x ^ p ^ k = 1) {x : F.G →* M} (h : Kind S x)
    (su : ∀ g, ∃ a, π a = x g) : ∃ x', Kind S x' ∧ ∀ g, π (x' g) = x g := by
  let _ : CommGroup M' := { groupOfIsUnit fun x => .of_pow_eq_one (ex x) (NeZero.ne _) with mul_comm := comm }
  choose l e using su
  let i := QuotientGroup.lift π.ker π le_rfl
  have inj : Injective i := (injective_iff_map_eq_one _).2 ((QuotientGroup.mk'_surjective _).forall.2 fun x => (QuotientGroup.eq_one_iff (N := π.ker) x).2)
  have e (g) : i (l g) = x g := e g
  obtain ⟨y, rfl⟩ : ∃ y, i.comp y = x := ⟨.mk' (fun g => l g) fun a b => inj (by rw [map_mul, e, e, e, map_mul]), MonoidHom.ext e⟩
  exact (lift_comm hS deep _ (QuotientGroup.mk'_surjective π.ker) ex (x := y) ⟨.desc y i h.lc inj, fun g m => (map_eq_one_iff i inj).1 (h.unr g m),
    fun v w g m => (map_eq_one_iff i inj).1 (h.tors v w g m)⟩).imp fun _ h => ⟨h.1, fun g => congrArg i (h.2 g)⟩

theorem exists_point [IsLocalRing R] [IsArtinianRing R] [IsLocalRing B] [IsArtinianRing B] (f : B →+* R) (su : Surjective f) {t : Fin n → B} {y : Mat n B}
    (ex : ∀ g : El n B, g - 1 ∈ Pres.el (maximalIdeal B) → TriangularMonoid.of t g ^ p ^ k = 1) {b} {P : GPt F n R} (h : IsLocPt b S P) (et : f ∘ t = P.t) (hη : P.η = 0)
    {γ} (hγ : γ ∈ S.homs ℤ_[p]) (g1 : ∃ g, γ g = 1) (wild : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → (p : ℤ_[p]) ^ k ∣ γ g)
    (ram : ∀ (w : Place p) (g : F.G), ↑g ∈ w.I → (p : ℤ_[p]) ^ k ∣ γ g) (pw : ∀ g (a : ℕ), (p : ℤ_[p]) ^ k ∣ γ g - a → (P.x g).y = (opow t y a).map f) :
    ∃ P' : GPt F n B, IsLocPt b S P' ∧ P'.map f = P ∧ P'.t = t ∧ (∀ g, ∃ i, (P'.x g).y = opow t y i) ∧ ∀ v, Wild v → ∀ g ∈ Dec v, (P'.x g).y = 1 := by
  have h' := isNilPt_iff.2 h
  let Y : TriangularMonoid t →* Ot t := ⟨⟨fun g => Ot.of t (El.y g), rfl⟩, fun _ _ => rfl⟩
  let H : Submonoid (TriangularMonoid t × Multiplicative (ZMod (p ^ k))) := (MonoidHom.mker (Pres.groupBaseChange₂ t (Ideal.Quotient.mk (maximalIdeal B)))).comap (MonoidHom.fst _ _) ⊓
    (Submonoid.powers (Ot.of t y, Multiplicative.ofAdd (1 : ZMod (p ^ k)))).comap (Y.prodMap (.id _))
  have pow (a : H) : ∃ i : ℕ, Y a.1.1 = Ot.of t y ^ i ∧ a.1.2.toAdd = i := a.2.2.imp fun i e => ⟨congr($e.1).symm, congr($e.2.toAdd).symm.trans (nsmul_one i)⟩
  let x : F.G →* TriangularMonoid (f ∘ t) × Multiplicative (ZMod (p ^ k)) := .prod ⟨⟨fun g => TriangularMonoid.of _ (P.x g), h.one⟩, fun a b => by rw [et]; exact h.mul a b⟩
    (.mk' (fun g => .ofAdd ((γ g).toZModPow k)) fun a b => by rw [hγ.1, map_add]; rfl)
  have lc : IsLocallyConstant x := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (isCont_int_iff.1 (h'.cont_y i j)).eventually_eq g,
      Filter.eventually_all.2 fun j => (isCont_int_iff.1 (h'.cont_e j)).eventually_eq g,
      Metric.tendsto_nhds.1 ((S.mem_homs_padic.1 hγ).2.1.tendsto g) _ (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-k : ℤ))] with g' a b c
    refine Prod.ext (El.ext (Matrix.ext a) (funext b)) ((RingHom.sub_mem_ker_iff (PadicInt.toZModPow k) (x := γ g') (y := γ g)).1 ?_)
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]; exact c.le
  have (r : R) : ∃ z, f z = r ∧ (r = 0 → z = 0) ∧ (r = 1 → z = 1) := by
    by_cases a : r = 0; · simp [a]
    by_cases b : r = 1 <;> simp [a, b, su r]
  choose s es s0 s1 using this
  have res {z : El n B} {g} (e : z.map f = P.x g) : z - 1 ∈ Pres.el (maximalIdeal B) := Pres.idealElements_mono (I := (maximalIdeal R).comap f) (fun _ n u => n (u.map f))
    ((Pres.res_comap f).2 (e ▸ ⟨fun i k => h.mem (.y g i k), fun j => h.mem (.e g j)⟩))
  have lf (g) (i : ℕ) (d : (p : ℤ_[p]) ^ k ∣ γ g - i) : El.map f ⟨opow t y i, s ∘ (P.x g).e⟩ = P.x g := El.ext (pw g i d).symm (funext fun _ => es _)
  have ord : Ot.of t y ^ p ^ k = 1 := by
    obtain ⟨g, e⟩ := g1
    rw [← pow_one (Ot.of t y)]
    exact (map_pow Y _ _).symm.trans (congrArg Y (ex _ (res (lf g 1 (by simp [e])))))
  have adj (a : H) : Y a.1.1 ∈ Algebra.adjoin B {Ot.of t y} := (pow a).elim fun i e => e.1 ▸ pow_mem (Algebra.self_mem_adjoin_singleton _ _) i
  obtain ⟨x', kd, e⟩ := lift_monoid (k := k) hS deep (((Pres.groupBaseChange₂ t f).prodMap (.id _)).comp H.subtype)
    (fun a b => Subtype.ext (Prod.ext (groupLaw_comm_of_mem_adjoin t y (adj a) (adj b)) (mul_comm a.1.2 _)))
    (fun a => Subtype.ext (Prod.ext (ex a.1.1 (Pres.res_iff.2 a.2.1)) (ZModModule.char_nsmul_eq_zero (p ^ k) a.1.2.toAdd))) (x := x)
    ⟨lc, fun g m => Prod.ext (h.unr g m) (m.elim fun w m => zmod_iff.2 (ram w g m.2)), fun v w g m => by
      have o : (P.x g).y = 1 := by simpa using pw g 0 (by simpa using wild _ w g m.1)
      exact Prod.ext (El.ext o ((congrArg El.e (uconj_cen (h.uni v) o)).symm.trans (h.tors v w g m).2)) (zmod_iff.2 (wild _ w g m.1))⟩
    fun g => by
      obtain ⟨i, e⟩ := ZMod.natCast_zmod_surjective ((γ g).toZModPow k)
      have := lf g i (zmod_iff.1 (by simp [e]))
      exact ⟨⟨(TriangularMonoid.of t ⟨opow t y i, s ∘ (P.x g).e⟩, .ofAdd i), Pres.res_iff.1 (res this), i, Prod.ext rfl (nsmul_one (A := ZMod (p ^ k)) i)⟩, Prod.ext this e⟩
  let el (a : H) : El n B := a.1.1
  let P' : GPt F n B := ⟨t, fun g => el (x' g), fun v => (P.k v).map s, 0⟩
  have eP : P'.map f = P := GPt.ext et (funext fun g => congr($(e g).1)) (by ext; exact es _) (by rw [hη]; ext; exact map_zero f)
  have one {g} (d : (p : ℤ_[p]) ^ k ∣ γ g) : (P'.x g).y = 1 := by
    obtain ⟨i, a, b⟩ := pow (x' g)
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 (b.symm.trans (congr($(e g).2.toAdd).trans (zmod_iff.2 d)))
    rwa [pow_mul, ord, one_pow] at a
  have uni (v) : IsUni (!up v) (P'.k v) := ⟨fun i k o => s0 _ ((h.uni v).1 i k o), fun i => s1 _ ((h.uni v).2 i)⟩
  have loc {v g} (w : Wild v) (m : g ∈ Dec v) : P'.loc v g = P'.x g := uconj_cen (uni v) (one (wild _ w g m))
  refine ⟨P', ⟨⟨⟨congrArg el x'.map_one, fun a b => congrArg el (x'.map_mul a b), fun i k => .of_isLocallyConstant (kd.lc.comp fun a => (el a).y i k),
    fun j => .of_isLocallyConstant (kd.lc.comp fun a => (el a).e j), fun g m => congrArg el (kd.unr g m), uni,
    fun v n => (congrArg (Matrix.map · s) (h.k_tame v n)).trans (Matrix.map_one s (s0 _ rfl) (s1 _ rfl)), fun v w g m i k o => ?_, fun v w g m => ?_⟩,
    fun w d => ?_, fun _ _ => rfl⟩, fun u => h.p_mem (map_natCast f p ▸ u.map f), fun c u => h.mem c ?_⟩, eP, rfl, fun g => (pow (x' g)).imp fun _ h => h.1,
    fun v w g m => one (wild _ w g m)⟩
  · rw [loc w m, one (wild _ w g m)]
    exact Matrix.one_apply_ne fun e => by simp [Out, e] at o
  · simp only [GPt.δ, loc w m.1, show P'.x g = 1 from congrArg el (kd.tors v w g m)]
    simp
  · rw [one (ram w.place _ d.marked.isTau.1.1)]
    simp [orderPolyShift, P']
  · have : f ((b.o n B).coord c) = (b.o n R).coord c := by cases c <;> simp [Frame.o, GPt.coord, Matrix.one_apply]
    rw [← eP, GPt.coord_map, ← this, ← map_sub]; exact u.map f

end ArtinAllFields.EisensteinLadder.SymbolVanishing
