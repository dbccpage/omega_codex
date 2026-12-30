import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.IntegralHeckeFunctions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.DiagonalConjugation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EnoughJets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {𝔜 : Chain O A} {a : J} {Q' : Set (Fin n ⊕ J)} {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)} {c m : ℕ}

theorem two_jets {U T : Type} [CommRing U] [Algebra O U] [CommRing T] [Algebra O T] {R : ArtinLocalAlgebra E.κ} {x x' : Tay E U R} {ψ : T →ₐ[O] U} (e : x'.comp ψ = x.comp ψ)
    {s t a b a' b'} (n : x.f (ψ t) ≠ 0) (h : ψ t * a - ψ s * b ∈ x.ker) (h' : ψ t * a' - ψ s * b' ∈ x'.ker) : x'.pt a' * x.pt b - x'.pt b' * x.pt a = 0 := by
  have e (t) : x'.f (ψ t) = x.f (ψ t) := congrArg (·.f t) e
  simp only [RingHom.mem_ker, map_sub, map_mul, e] at h h'
  have : ¬ IsUnit (x'.f a' * x.f b - x'.f b' * x.f a) := fun u => n (u.mul_right_eq_zero.1 (by linear_combination x.f b * h' - x'.f b' * h))
  exact FaithfulSMul.algebraMap_injective E.Λ E.κ (by simpa [Lat.unit_iff_r, Tay.res] using this)

theorem IsRegularSheetPoint.enough {z : PlainUniversalRingEmpty O D k →ₐ[O] E.Λ} (o : IsRegularSheetPoint S 𝔜 (RingHom.ker z)) {t} (n : t ∉ pl k S 𝔜 ∅) :
    ∃ (R : _) (x : Tay E _ R), x.pt = z ∧ fl O S 0 ∅ 1 ≤ x.ker ∧ x.f t ≠ 0 :=
  enough_res p VerticalConstants.res_ser (isCNL_quotient_of_fl_le isAssociativeExponents_zero le_rfl (ne_top_of_le_ne_top o.prime.ne_top o.ge)) z o.reg'.le (by rwa [o.eq])

theorem scale_eq (h : IsFigure d Q Z e) (h' : IsFigure d Q' Z e) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (loc : IsLocalHom z)
    (nz : ∀ q, z (parameters₂ (uP O D J n) q) = 0 → ∀ i j, ex d q (e i) (e j) = 0) (o : IsRegularSheetPoint S 𝔜 (RingHom.ker (z.comp (figureAlgHom O D d Q e))))
    (o' : IsRegularSheetPoint S 𝔜 (RingHom.ker (z.comp (figureAlgHom O D d Q' e)))) {θ : NormalisedHeckeRing 𝔜 S k} {a b a' b'} (v : Val θ a b) (v' : Val θ a' b') :
    figureAlgHom O D d Q' e a' * figureAlgHom O D d Q e b - figureAlgHom O D d Q' e b' * figureAlgHom O D d Q e a ∈ RingHom.ker z := by
  obtain ⟨s, t, nt, f⟩ := o.frac θ
  obtain ⟨R, x, pt, l, nt⟩ := o.enough nt
  have ne (Q i j) : mon d Q (parameters₂ ((uP O D J n).map z)) (e i) (e j) ≠ 0 := mon_ne fun q _ => by rw [FigureSolutions.parameters_map]; exact (nz q · i j)
  obtain ⟨x', pt', l', -, eq⟩ := move isAssociativeExponents_zero isAssociativeExponents_zero x (by rw [pt]; exact local_comp loc _) l _ (local_comp loc _)
    ((congrArg (fun f : _ →ₐ[O] E.Λ => (uP O D Empty k).map f) pt).trans (h.map_eq z)) (h'.map_eq z)
    (by rintro (j | ⟨⟨⟩⟩); exact mul_ne_zero (ne _ _ _) (ne _ _ _)) (figureMatrix d ∅ e (parameters₂ ((uP O D J n).map z))) _ _ (ne Q 0) (ne Q' 0)
    (fun y => by rw [mat_chain]; exact h.pre.conj y) fun y => by rw [mat_chain]; exact h'.pre.conj y
  rw [hk_id_eq_dataP] at eq; rw [← pt] at o; rw [← pt'] at o'
  have := two_jets eq nt (o.jet l (v s t f)) (o'.jet l' (v' s t f))
  rw [pt, pt'] at this
  rw [RingHom.mem_ker, map_sub z, map_mul z, map_mul z]; exact this

theorem fl_le_ker_comp_subP {B : Type} [CommRing B] [Algebra O B] (f : PlainUniversalRingEmpty O D k →ₐ[O] B) (le : c + m ≤ k) (l : fl O S 0 ∅ 1 ≤ RingHom.ker f)
    (t : ∀ j : Fin k, j.1 ∈ ends c m → (uP O D Empty k).t j ∈ RingHom.ker f) : fl O S 0 ∅ 1 ≤ RingHom.ker (f.comp (subSolutionHom O D k c m)) := by
  obtain ⟨a, -, h⟩ := (fl_le_ker_iff f).1 l
  refine (fl_le_ker_iff _).2 ⟨plainSolutionIdeal_sub ⟨isAssociativeExponents_zero, .inl rfl⟩ le a t, nofun, ?_⟩
  rw [FigureSolutions.map_comp, FigureSolutions.uP_map_subP le]
  generalize uP O D Empty k = P at h
  exact ⟨h.w, fun v g i j o => h.tri v g (sh c i) (sh c j) (by simpa only [Out, (sh_mono le).lt_iff_lt] using o), fun v g i => h.chr v g (sh c i)⟩

variable (d Q Z e π a) in
structure Fits : Prop extends IsFigure d Q Z e where
  ord : StrictMono (π.symm ∘ e)
  disc : .inr a ∉ Q
  le : Z ⊆ Q
theorem Fits.mono (h : Fits d Q ∅ e π a) (l : Z ⊆ Q) : Fits d Q Z e π a := ⟨h.toIsFigure.mono (Set.empty_subset _) l, h.ord, h.disc, l⟩

variable (S d Z π 𝔭 𝔮) in
structure Pt : Prop where
  prime : 𝔮.IsPrime
  mem : fl O S d Z π ≤ 𝔮
  le : 𝔮 ≤ 𝔭
  memOfParameterMem : ∀ q, parameters₂ (uP O D J n) q ∈ 𝔮 → q ∈ Z

variable (d Z e) in
def Cuts (Z' : Set ℕ) : Prop := ∀ j : Fin k, j.1 ∈ Z' → ∃ q ∈ Z, 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)

variable (S d 𝔜 a 𝔭) in
structure Near : Prop where
  char : (p : PlainUniversalRing O D J n) ∉ 𝔭
  gen : ∀ {Z π}, fl O S d Z π ≤ 𝔭 → Comp (fl O S d Z π) (sat (fl O S d Z π) 𝔭) 𝔭 ∧ Pt S d Z π 𝔭 (sat (fl O S d Z π) 𝔭)
  div : ∀ {k} {e : Fin (k + 1) → _} {Q Z π 𝔮 Z'}, Fits d Q Z e π a → Pt S d Z π 𝔭 𝔮 → Cuts d Z e Z' →
    Comp (fl O S 0 (edges Z') 1) (pl k S 𝔜 Z') (𝔮.comap (figureAlgHom O D d Q e))

theorem Near.sheet (N : Near S d 𝔜 a 𝔭) (F : Fits d Q Z e π a) (P : Pt S d Z π 𝔭 𝔮) : IsRegularSheetPoint S 𝔜 (𝔮.comap (figureAlgHom O D d Q e)) := by
  have := N.div (Z' := ∅) F P fun _ => False.elim
  rwa [show edges (k := k) ∅ = ∅ by simp [edges]] at this

theorem Near.dom (N : Near S d 𝔜 a 𝔭) (F : Fits d Q ∅ id 1 a) {t} (nt : plainDataHom O D n t ∉ pl n S 𝔜 ∅) : Dom S d 𝔭 t := by
  intro E z loc _ l le ne
  obtain ⟨R, x, pt, lx, nt⟩ := IsRegularSheetPoint.enough (z := z.comp (figureAlgHom O D d Q id)) (N.sheet F ⟨RingHom.ker_isPrime z, l, le, ne⟩) nt
  have s := (Std.plainSolutionIdeal_le ⟨F.ok, .inl rfl⟩ z).1 (plainSolutionIdeal_le_fl.trans l)
  have eq {P : Pl D J n E.Λ} (s : IsPlainSolution d D.K.G E.Λ S P) : P = P.push id id P.t P.l (dat d id P).η := by
    refine Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (s.c_e v g)) (funext fun g => El.ext rfl (congrArg El.e (s.x g) :))
      (funext₂ fun v i => ?_) (funext fun v => El.ext rfl (s.j_e v)) rfl rfl
    simp only [Pl.push, dat]
    rw [(Summands₂.mon_charpoly _).mod_eq (r := poly (P.η v)) 0 (fun _ => Summands₂.coeff_poly_of_lt _) (by rw [mul_zero, add_zero]), Summands₂.coeff_poly]
  have ne (q) : parameters₂ ((uP O D J n).map z) q ≠ 0 := by rw [FigureSolutions.parameters_map]; exact ne q
  obtain ⟨x', pt', l', c, eq⟩ := move isAssociativeExponents_zero F.ok x (by rw [pt]; exact local_comp loc _) lx z loc
    ((congrArg (fun f : _ →ₐ[O] E.Λ => (uP O D Empty n).map f) pt).trans (F.map_eq z)) (eq s) ne (figureMatrix d ∅ id (parameters₂ ((uP O D J n).map z)))
    (mon d Q (parameters₂ ((uP O D J n).map z)) 0) (fun _ => 1) (fun _ => mon_ne fun q _ z => (ne q z).elim) (fun _ => one_ne_zero)
    (fun y => by rw [mat_chain]; exact F.pre.conj y) fun _ _ _ => mul_comm ..
  rw [hk_id_eq_dataP] at eq
  exact ⟨R, x', pt', l', c, (congrArg (·.f t) eq).trans_ne nt⟩

theorem Near.point (N : Near S d 𝔜 a 𝔭) (ok : d.Ok) (P : Pt S d Z π 𝔭 𝔮) : ∃ (E : Scal O) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ), IsLocalHom z ∧ RingHom.ker z = 𝔮 := by
  have noe {R : Type} [CommRing R] (_ : IsCNL R) : IsNoetherianRing R := inferInstance
  have ex {σ : Type} {𝔭 : Ideal (Ser O σ)} (_ : 𝔭.IsPrime) (_ : IsNoetherianRing (_ ⧸ 𝔭)) (h) := exists_scal (p := p) (𝔭 := 𝔭) h Polynomial.monic_one
  obtain ⟨E, z, loc, ker, -⟩ := ex P.prime (noe (isCNL_quotient_of_fl_le ok P.mem P.prime.ne_top)) fun m => N.char (P.le m)
  exact ⟨E, z, loc, ker⟩

theorem Near.summand (N : Near S d 𝔜 a 𝔭) (F : Fits d Q Z e π a) {B B' : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra O B] [CommRing B'] [IsDomain B']
    [Algebra O B'] {ι' : PlainUniversalRing O D J n →ₐ[O] B'} (P : Pt S d Z π 𝔭 (RingHom.ker ι')) {ι : PlainUniversalRingEmpty O D k →ₐ[O] B} {g : B →ₐ[O] B'}
    (eq : g.comp ι = ι'.comp (figureAlgHom O D d Q e)) {Z'} (cut : Cuts d Z e Z') (l : fl O S 0 (edges Z') 1 ≤ RingHom.ker ι) (one : Q = Q' ∨ Z.Subsingleton)
    (F₁ : Fits d Q' Z (e ∘ (sh c : Fin (m + 1) → Fin (k + 1))) 1 a) (ar : c + m ≤ k ∧ m < k ∧ ∀ j < k, j ∈ ends c m → j ∈ Z') :
    ∃ h : NormalisedHeckeRing 𝔜 S m →ₐ[O] B, Above h (ι.comp (subSolutionHom O D k c m)) ∧ Above (g.comp h) (ι'.comp (figureAlgHom O D d Q' (e ∘ sh c))) := by
  obtain ⟨le, lt, en⟩ := ar
  have s := F.pre.sub le
  have F₀ : Fits d Q Z (e ∘ (sh c : Fin (m + 1) → Fin (k + 1))) π a :=
    ⟨⟨s.ok, s.inj, s.add, s.pos, F₁.cut, fun _ m n => (n (F.le m)).elim⟩, F.ord.comp (sh_mono le), F.disc, F.le⟩
  have o := N.sheet F₀ P
  have o' := N.sheet ⟨F₁.toIsFigure, F₀.ord, F₁.disc, F₁.le⟩ P
  have eq : g.comp (ι.comp (subSolutionHom O D k c m)) = ι'.comp (figureAlgHom O D d Q (e ∘ sh c)) := by
    rw [← AlgHom.comp_assoc, eq]
    refine F.comp_sub ι' le fun j h => ?_
    obtain ⟨q, z, pos⟩ := cut j (en j j.2 h)
    rw [FigureSolutions.parameters_map, ← zero_dvd_iff, ← RingHom.mem_ker.1 (P.mem (prm_mem_fl_of_mem z))]
    exact dvd_figureParam (τ := ι' ∘ parameters₂ (uP O D J n)) (F.le z) pos
  obtain ⟨h, ab⟩ := IsRegularSheetPoint.exists (x := ι.comp (subSolutionHom O D k c m)) (o.mono (RingHom.ker_isPrime _)
    (fl_le_ker_comp_subP ι le (fl_empty_le_fl.trans l) fun j h => l (prm_mem_fl_of_mem (q := .inl j) ⟨j, en j j.2 h, rfl⟩))
    fun r z => (DFunLike.congr_fun eq r).symm.trans ((congrArg g z).trans (map_zero g)))
  have ab' := o.comp ab g fun b n => .of_ne_zero ((DFunLike.congr_fun eq b).trans_ne n)
  rw [eq] at ab'
  refine ⟨h, ab, ?_⟩
  obtain rfl | one := one
  · exact ab'
  refine o'.above o'.reg.le (fun _ => .of_ne_zero) fun θ a' b' v' => ?_
  obtain ⟨a, b, r, val, v⟩ := ab'.2 θ
  refine cross_val (x := ι') ?_ r val
  obtain ⟨E, z, loc, ker⟩ := N.point F.ok P
  rw [← ker] at o o' P ⊢
  obtain ⟨q, hq, zero, -⟩ := F₁.cut.resolve_left fun s => by
    have := (Fintype.card_le_of_injective _ F.inj).trans (Fintype.card_le_of_surjective _ s); simp only [Fintype.card_fin] at this; omega
  exact scale_eq F₀.toIsFigure F₁.toIsFigure z loc (fun q' m => one hq (P.memOfParameterMem q' m) ▸ zero) o o' v v'

theorem Near.face [IsIntegrallyClosed E.Λ] {R : ArtinLocalAlgebra E.κ} {x : Tay E (PlainUniversalRing O D J n) R} (N : Near S d 𝔜 a x.prime) (loc : IsLocalHom x.pt) (F : Fits d Q Z e π a) (l : fl O S d Z π ≤ x.ker)
    (C : Cut k) (cut : Cuts d Z e {C.edge}) (one : Q = Q' ∨ Z.Subsingleton) {e₁ : Fin (C.k + 1) → _} {e₂ : Fin (C.k' + 1) → _}
    (F₁ : Fits d Q' Z e₁ 1 a) (F₂ : Fits d Q' Z e₂ 1 a) (s₁ : e ∘ sh C.c = e₁) (s₂ : e ∘ sh C.c' = e₂)
    (o₁ : IsRegularSheetPoint S 𝔜 (x.comp (figureAlgHom O D d Q' e₁)).prime) (o₂ : IsRegularSheetPoint S 𝔜 (x.comp (figureAlgHom O D d Q' e₂)).prime) :
    ∃ (h : Tay E (NormalisedHeckeRing 𝔜 S k) R) (h₁ : _) (h₂ : _), OnFace C h h₁ h₂ ∧ Over (sat (fl O S d ∅ π) x.prime) (figureAlgHom O D d Q e) h.f x.f ∧
      (IsRegularSheetPoint S 𝔜 (x.comp (figureAlgHom O D d Q e)).prime → Above h.f (x.comp (figureAlgHom O D d Q e)).f) ∧
      Above h₁.f (x.comp (figureAlgHom O D d Q' e₁)).f ∧ Above h₂.f (x.comp (figureAlgHom O D d Q' e₂)).f := by
  subst s₁ s₂
  obtain ⟨co, P⟩ := N.gen (l.trans (ker_le x))
  obtain ⟨B', _, _, _, _, ι', nm', fin'⟩ := co.norm F.ok
  obtain ⟨y, rfl⟩ := nm'.jet fin' x co.reg (co.jet l)
  rw [← nm'.ker] at P
  have dv := N.div F P cut
  have o := N.sheet F P
  obtain ⟨B, _, dom, _, _, ι, nm, fin⟩ := dv.norm isAssociativeExponents_zero
  obtain ⟨g, eq⟩ := nm.lift (ι'.comp (figureAlgHom O D d Q e)) dv.reg
  have ge := dv.ge.trans nm.ker.ge
  have ar : (C.c + C.k ≤ k ∧ C.k < k ∧ ∀ j < k, j + 1 = C.c ∨ j = C.c + C.k → j = C.edge) ∧
      C.c' + C.k' ≤ k ∧ C.k' < k ∧ ∀ j < k, j + 1 = C.c' ∨ j = C.c' + C.k' → j = C.edge := by
    have := C.sum; clear * - this; simp only [Cut.c, Cut.c', Cut.edge]
    cases C.first <;> simp only [cond_true, cond_false] <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨h₁, a₁, b₁⟩ := N.summand F P eq cut ge one F₁ ar.1
  obtain ⟨h₂, a₂, b₂⟩ := N.summand F P eq cut ge one F₂ ar.2
  obtain ⟨h, ab⟩ := IsRegularSheetPoint.exists (x := ι) (o.mono (RingHom.ker_isPrime _) (fl_empty_le_fl.trans ge) (nm.ker.le.trans dv.reg.le))
  have ab' := o.comp ab g fun b n => .of_ne_zero ((DFunLike.congr_fun eq b).trans_ne n)
  rw [eq] at ab'
  exact ⟨y.comp (g.comp h), y.comp (g.comp h₁), y.comp (g.comp h₂), ⟨B, _, dom, _, ι, y.comp g, h, h₁, h₂, fin, 
    by rw [Tay.comp_pt, AlgHom.comp_assoc, eq]; exact local_comp loc (figureAlgHom O D d Q e), nm.ker, ab, a₁, a₂, rfl, rfl, rfl⟩,
    (Over.of_above ab' ((sat_mono fl_empty_le_fl le_rfl).trans nm'.ker.ge)).map y.f, fun o => IsRegularSheetPoint.comp_jet (x := ι'.comp _) y o ab',
    IsRegularSheetPoint.comp_jet (x := ι'.comp _) y o₁ b₁, IsRegularSheetPoint.comp_jet (x := ι'.comp _) y o₂ b₂⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
