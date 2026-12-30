import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.CarryCocycle
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Nil
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Gal.Univ (ext_coord map_comp map_o o_mem eq_bot_of_le_sq ev_mem poly_mem integral_of_nil proj oIdeal oIdeal_le oIdeal_map der_fg toDer not_wild)
open Filter Topology
variable {A' : Type} [CommRing A'] {P : GPt F n R}

theorem nil_o (h : IsNilpotent (p : R)) : IsNilLift b S (b.frame.o n R) :=
  ⟨.of_isPt' (Univ.nil_o (S := wildLev F) h).1 (fun _ => .inl) S.isLevel.2 fun _ _ => rfl, h, by simp⟩

theorem nil_map (h : IsNilLift b S P) (f : R →+* R') : IsNilLift b S (P.map f) :=
  ⟨h.1.map' (.id _) le_rfl f (by simp), by simpa using h.2.map f, fun c => by simpa [map_o] using (h.3 c).map f⟩

theorem pt_of_sep [Algebra A R] {ι : Type} {B : ι → Type} [∀ i, CommRing (B i)] {_ : ∀ i, Algebra A' (B i)} (f : ∀ i, R →+* B i)
    (s : ∀ x y, (∀ i, f i x = f i y) → x = y) (h : ∀ i, IsLift b S A' (P.map (f i)))
    (c : ∀ u : F.G → R, (∀ i, IsCont A' fun g => f i (u g)) → IsCont A u) : IsLift b S A P := by
  have sm (x y : Mat n R) (e : ∀ i, x.map (f i) = y.map (f i)) : x = y := Matrix.ext fun a k => s _ _ fun i => congrFun₂ (e i) a k
  have se (x y : El n R) (e : ∀ i, x.map (f i) = y.map (f i)) : x = y :=
    El.ext (sm _ _ fun i => congrArg El.y (e i)) (funext fun j => s _ _ fun i => congrFun (congrArg El.e (e i)) j)
  exact
  { one := se _ _ fun i => by simpa using (h i).one
    mul g k := se _ _ fun i => by simpa only [map_groupMul, b.map_carry, map_kappa] using! (h i).mul g k
    mul_y g k := sm _ _ fun i => ((h i).mul_y g k).trans (map_orderMul ..).symm
    dets v m := funext fun a => s _ _ fun i => by simpa using congrFun ((dets_map (f i) _).symm.trans ((h i).dets v m)) a
    cont_y a k := c _ fun i => (h i).cont_y a k
    cont_e j := c _ fun i => (h i).cont_e j
    unr g m := se _ _ fun i => by simpa using (h i).unr g m
    uni v := ⟨fun a k o => s _ _ fun i => by simpa using ((h i).uni v).1 a k o, fun a => s _ _ fun i => by simpa using ((h i).uni v).2 a⟩
    k_tame v w := sm _ _ fun i => by simpa using (h i).k_tame v w
    tri v w g m a k o := s _ _ fun i => by simpa using (h i).tri v w g m a k o
    tors v w g m := ⟨fun a => s _ _ fun i => by simpa using ((h i).tors v w g m).1 a,
      funext fun j => s _ _ fun i => by simpa using congrFun ((h i).tors v w g m).2 j⟩
    chart w d := sm _ _ fun i => by simpa [GPt.map, Matrix.map_add, map_orderPolyShift] using (h i).chart w d
    η_zero w d := funext fun a => s _ _ fun i => by simpa using congrFun ((h i).η_zero w d) a }

theorem coord_mem [Algebra A R] (h : IsLift b S A P) {B : Set R} (h0 : 0 ∈ B) (h1 : 1 ∈ B) (t : ∀ j, P.t j ∈ B) (y : ∀ i k g, (P.x g).y i k ∈ B)
    (e : ∀ j g, (P.x g).e j ∈ B) (k : ∀ v ∈ S.primes, ∀ i k, P.k v i k ∈ B) (η : ∀ v ∈ S.primes, ∀ i, P.η v i ∈ B) : ∀ c, P.coord c ∈ B
  | .t _ => t _
  | .y .. => y ..
  | .e .. => e ..
  | .k v i l => by
    by_cases w : Wild v
    · exact k v (S.mem_primes.2 (S.isLevel.2 w)) i l
    · rw [GPt.coord, h.k_tame v w, Matrix.one_apply]; split_ifs <;> assumption
  | .η v i => by
    by_cases w : v.place ∈ S
    · exact η v (S.mem_primes.2 w) i
    · rwa [GPt.coord, h.η_zero v fun a => w a.2]

variable (n b S) in
theorem exists_coords : ∃ C : Finset (Coord F n), ∀ (R : Type) [CommRing R] (P : GPt F n R), IsNilLift b S P →
    ∀ B : Subring R, (∀ c ∈ C, P.coord c ∈ B) → ∀ c, P.coord c ∈ B := by
  obtain ⟨s, hs, H⟩ := exists_generators (K := F.K) (S ⊔ b.lev).isLevel.1
  let s' : Set F.G := Subtype.val ⁻¹' (s : Set (𝔾 p)) ∪ tau '' b.null
  have fs : s'.Finite := (s.finite_toSet.preimage Subtype.val_injective.injOn).union (b.null.finite_toSet.image _)
  have : ∀ᶠ C : Finset (Coord F n) in atTop, (∀ j, .t j ∈ C) ∧ (∀ g ∈ s' ∪ s'⁻¹, (∀ i k, .y g i k ∈ C) ∧ ∀ j, .e g j ∈ C) ∧
      (∀ v ∈ S.primes, ∀ i k, .k v i k ∈ C) ∧ ∀ v ∈ S.primes, ∀ i, .η v i ∈ C := by
    simp only [eventually_and, (fs.union fs.inv).eventually_all, eventually_all_finset, eventually_all (ι := Fin _), ev_mem, implies_true, and_self]
  obtain ⟨C, t, x, k, η⟩ := this.exists
  refine ⟨C, fun R _ P h B hB => ?_⟩
  let t' (j) : B := ⟨P.t j, hB _ (t j)⟩
  have mul (y z) : (groupLaw₂ t' y z).map B.subtype = groupLaw₂ P.t (y.map B.subtype) (z.map B.subtype) := map_groupMul ..
  let N : Submonoid (TriangularMonoid P.t) := MonoidHom.mrange (groupBaseChange B.subtype t')
  have gen g (m : g ∈ s' ∪ s'⁻¹) : ∃ y : El n B, y.map B.subtype = P.x g :=
    ⟨⟨.of fun i k => ⟨_, hB _ ((x g m).1 i k)⟩, fun j => ⟨_, hB _ ((x g m).2 j)⟩⟩, rfl⟩
  let M : Submonoid F.G :=
    { carrier := {g | ∃ y : El n B, y.map B.subtype = P.x g}
      one_mem' := ⟨1, by rw [h.one, El.map_one]⟩
      mul_mem' := fun {g g'} ⟨y, a⟩ ⟨z, c⟩ => by
        obtain ⟨u, e⟩ : ∃ u : El n B, u.map B.subtype = b.carry P.t (kappa P.t P.x) g g' := b.carry_mem N fun w m _ =>
          N.mul_mem (gen (tau w) (.inl (.inr ⟨w, m, rfl⟩))) (gen (tau w)⁻¹ (.inr (.inr ⟨w, m, (inv_inv _).symm⟩)))
        obtain ⟨d, i⟩ := central_inv (t := t') (c := u) (fun j a => ((Commute.all _ a).isNilpotent_mul_right
          ((IsNilpotent.map_iff B.subtype_injective).1 (by simpa [GPt.coord, Frame.o] using h.nil (.t j)))).isUnit_one_sub)
          (Matrix.map_injective B.subtype_injective ((congrArg El.y e).trans ((b.carry_y fun w _ => h.1.kappa_y w).trans (by simp))))
        exact ⟨groupLaw₂ t' (groupLaw₂ t' y z) d, by rw [mul, mul, a, c, ← h.mul, ← e, el_gmul_assoc, ← mul, i, El.map_one, groupMul_one]⟩ }
  have l : (Subgroup.closure (s' ∪ h.1.ker)).toSubmonoid ≤ M := by
    have k g (m : g ∈ h.1.ker) : g ∈ M := ⟨1, by rw [m.2, El.map_one]⟩
    rw [Subgroup.closure_toSubmonoid, Submonoid.closure_le]
    rintro g ((m | m) | m | m)
    exacts [gen g (.inl m), k g m, gen g (.inr m), k g (h.1.ker.inv_mem_iff.1 m)]
  have e := H ⟨_, h.galPExt.isOpen⟩ h.galPExt fun w hw g m => ⟨⟨g, m.2⟩,
    ⟨b.mem_ker.2 fun v a => b.r_unr v a _ ⟨w, fun a => hw (le_sup_right (a := S) a), m.1⟩, h.1.unr' _ ⟨w, fun a => hw (le_sup_left (b := b.lev) a), m.1⟩⟩, rfl⟩
  have e : F.G ≤ (Subgroup.closure (s' ∪ h.1.ker)).map F.G.subtype := e.ge.trans (sup_le
    ((Subgroup.closure_le _).2 fun g m => ⟨⟨g, hs g m⟩, Subgroup.subset_closure (.inl (.inl m)), rfl⟩) (Subgroup.map_mono fun g m => Subgroup.subset_closure (.inr m)))
  have all (g : F.G) : g ∈ M := l ((Subgroup.mem_map_iff_mem F.G.subtype_injective).1 (e g.2))
  refine coord_mem h.1 B.zero_mem B.one_mem (fun j => hB _ (t j)) (fun i k g => ?_) (fun j g => ?_)
    (fun v m i l => hB _ (k v m i l)) fun v m i => hB _ (η v m i)
  all_goals obtain ⟨y, e⟩ := all g; rw [← e]
  exacts [(y.y i k).2, (y.e j).2]

theorem exists_finite (h : IsNilLift b S P) : ∃ B : Subring R, Finite B ∧ ∀ c, P.coord c ∈ B := by
  obtain ⟨C, H⟩ := exists_coords n b S
  refine ⟨(Algebra.adjoin ℤ (P.coord '' C)).toSubring, ?_, H R P h _ fun c m => Algebra.subset_adjoin ⟨c, m, rfl⟩⟩
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := ℤ) (C.finite_toSet.image P.coord) (Set.forall_mem_image.2 fun c _ => by
    simpa using (integral_of_nil (A := ℤ) (h.nil c)).add (o_mem (b := b.frame) (integralClosure ℤ R).toSubring c))
  obtain ⟨m, e⟩ := h.nil_p
  exact Module.finite_of_fg_torsion (Algebra.adjoin ℤ (P.coord '' C)) fun x =>
    ⟨⟨p ^ m, by simp [(Fact.out : p.Prime).ne_zero]⟩, Subtype.ext (by simp [e])⟩

theorem nil_quot {ι : Type} [Finite ι] {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, R →+* B i) (K : Ideal R)
    (hK : ∀ x, x ∈ K ↔ ∀ i, f i x = 0) (h : ∀ i, IsNilLift b S (P.map (f i))) : IsNilLift b S (P.map (Ideal.Quotient.mk K)) := by
  have key (R : Type) [CommRing R] (P : GPt F n R) (f : ∀ i, R →+* B i) (s : ∀ x y, (∀ i, f i x = f i y) → x = y)
      (h : ∀ i, IsNilLift b S (P.map (f i))) : IsNilLift b S P := by
    have N (x) (h : ∀ i, IsNilpotent (f i x)) : IsNilpotent x := by
      choose m e using h
      obtain ⟨M, hM⟩ := Finite.exists_le m
      exact ⟨M, s _ _ fun i => by simpa using pow_eq_zero_of_le (hM i) (e i)⟩
    refine ⟨pt_of_sep f s (fun i => (h i).1) fun u c => ?_, N _ fun i => by simpa using (h i).2, fun c => N _ fun i => by simpa [map_o] using (h i).3 c⟩
    exact isCont_int_iff.2 ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (eventually_all.2 fun i => (isCont_int_iff.1 (c i)).eventually_eq g).mono fun _ => s _ _)
  refine key _ _ (fun i => Ideal.Quotient.lift K (f i) fun x m => (hK x).1 m i) ?_ h
  rintro ⟨x⟩ ⟨y⟩ e
  exact Ideal.Quotient.eq.2 ((hK _).2 fun i => by rw [map_sub, sub_eq_zero]; exact e i)

variable (p) {B : Type} [CommRing B] [Algebra ℤ_[p] B] (𝒥 : Set (Ideal B)) in
theorem pro_top (Q : GPt F n B) (h : ∀ J ∈ 𝒥, Finite (B ⧸ J) ∧ IsNilLift b S (Q.map (Ideal.Quotient.mk J))) :
    ∃ _ : TopologicalSpace (Build.pro p 𝒥), IsTopologicalRing (Build.pro p 𝒥) ∧ CompactSpace (Build.pro p 𝒥) ∧ T2Space (Build.pro p 𝒥) ∧
      ∀ y, ∀ U ∈ 𝓝 y, ∃ K : Ideal (Build.pro p 𝒥), IsNilLift b S ((Q.map (Build.toPro p 𝒥)).map (Ideal.Quotient.mk K)) ∧
        (∃ q, Build.toPro p 𝒥 q - y ∈ K) ∧ ∀ z, z - y ∈ K → z ∈ U := by
  classical
  let _ (J : 𝒥) : TopologicalSpace (B ⧸ J.1) := ⊥
  have (J : 𝒥) : DiscreteTopology (B ⧸ J.1) := ⟨rfl⟩
  have (J : 𝒥) := (h J J.2).1
  have c : IsClosed (Build.pro p 𝒥 : Set (∀ J : 𝒥, B ⧸ J.1)) := isClosed_of_closure_subset fun y m s => by
    obtain ⟨z, a, c⟩ := mem_closure_iff.1 m _ (isOpen_set_pi (s := fun J => {y J})
      (s.finite_toSet.preimage (f := (Subtype.val : 𝒥 → _)) Subtype.val_injective.injOn) fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact (c s).imp fun f e J m => (a J m).symm.trans (e J m)
  refine ⟨inferInstance, inferInstanceAs (IsTopologicalRing (Build.pro p 𝒥).toSubring), isCompact_iff_compactSpace.1 c.isCompact, inferInstance, fun y U m => ?_⟩
  obtain ⟨V, m, l⟩ := (mem_nhds_induced Subtype.val y U).1 m
  rw [nhds_pi] at m
  obtain ⟨s, t, ht, l'⟩ := Filter.mem_pi'.1 m
  have hK (x) : x ∈ (⨅ J : s, RingHom.ker (proj p 𝒥 J.1)) ↔ ∀ J : s, proj p 𝒥 J.1 x = 0 := Submodule.mem_iInf _
  refine ⟨_, nil_quot (fun J : s => proj p 𝒥 J.1) _ hK fun J => (h J.1 J.1.2).2, ?_, fun z m => l (l' fun J hJ => ?_)⟩
  · exact (y.2 (s.image Subtype.val)).imp fun q e => (hK _).2 fun J => sub_eq_zero.2 (e J.1 (Finset.mem_image_of_mem _ J.2)).symm
  · rw [show z.1 J = y.1 J from sub_eq_zero.1 ((hK _).1 m ⟨J, hJ⟩)]; exact mem_of_mem_nhds (ht J)

unseal 𝒴 universalLift in
theorem exists_hom (h : IsNilLift b S P) : ∃ f : 𝒴 n b S →+* R, (universalLift n b S).map f = P := by
  obtain ⟨m, e⟩ := h.nil_p
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Coord F n) ℤ_[p] →+* R, ∀ c, f (.X c) = P.coord c :=
    ⟨MvPolynomial.eval₂Hom ((ZMod.castHom (ringChar.dvd (R := R) (x := p ^ m) (by simpa using e)) R).comp (PadicInt.toZModPow m)) P.coord, by simp⟩
  have eq : (GPt.ofCoord MvPolynomial.X).map f = P := ext_coord (by simp [hf])
  obtain ⟨B, _, hB⟩ := exists_finite h
  have i : RingHom.ker f ∈ ideals n b S := by
    refine ⟨.of_injective (fun x => (⟨f.kerLift x, ?_⟩ : B)) fun _ _ e => f.kerLift_injective (congrArg Subtype.val e),
      nil_quot (P := .ofCoord MvPolynomial.X) (fun _ : Unit => f) (RingHom.ker f) (by simp) fun _ => eq ▸ h⟩
    obtain ⟨q⟩ := x
    exact poly_mem h.nil_p f B (by simpa [hf] using hB) q
  exact ⟨f.kerLift.comp (proj p _ ⟨_, i⟩), eq⟩

theorem pow_le_ker (g : (oIdeal b.frame P).FG) {f : R →+* R'} (h : IsNilLift b S (P.map f)) : ∃ m : ℕ, oIdeal b.frame P ^ m ≤ RingHom.ker f := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ g
  rw [RingHom.ker, ← Ideal.comap_radical, ← Ideal.map_le_iff_le_comap, oIdeal_map]
  exact oIdeal_le.2 ⟨h.2, h.3⟩

variable (b S P) in
structure Good : Prop where
  noeth : IsNoetherianRing R
  complete : IsAdicComplete (oIdeal b.frame P) R
  nat : ∀ y : R, ∃ a : Fin p, y - (a.1 : R) ∈ oIdeal b.frame P
  sep : ∀ y : R, (∀ K, IsNilLift b S (P.map (Ideal.Quotient.mk K)) → y ∈ K) → y = 0

theorem good_of_top (f : MvPolynomial (Coord F n) ℤ_[p] →+* R) (hf : ∀ c, P.coord c = f (.X c))
    (h : ∃ _ : TopologicalSpace R, IsTopologicalRing R ∧ CompactSpace R ∧ T2Space R ∧ ∀ y, ∀ U ∈ 𝓝 y, ∃ K : Ideal R,
      IsNilLift b S (P.map (Ideal.Quotient.mk K)) ∧ (∃ q, f q - y ∈ K) ∧ ∀ z, z - y ∈ K → z ∈ U)
    (ne : oIdeal b.frame P ≠ ⊤) : Good b S P ∧ (oIdeal b.frame P).IsMaximal := by
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨C, hC⟩ := exists_coords n b S
  let I : Ideal R := .span (insert (p : R) ((fun c => P.coord c - (b.frame.o n R).coord c) '' C))
  have fg : I.FG := Submodule.fg_span ((C.finite_toSet.image _).insert _)
  have pI : (p : R) ∈ I := Ideal.subset_span (.inl rfl)
  have le : I ≤ oIdeal b.frame P := Ideal.span_mono (Set.insert_subset_insert (Set.image_subset_range _ _))
  have cl {J : Ideal R} (g : J.FG) (a : R) : IsClosed {y | y - a ∈ J} := (Ideal.isCompact_of_fg g).isClosed.preimage (continuous_sub_right a)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top ne le)
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 pI)
  let ι : ZMod p →+* R ⧸ I := ZMod.castHom dvd_rfl _
  let B : Subring R := ι.range.comap (Ideal.Quotient.mk I)
  have hB (y) : y ∈ B ↔ ∃ a : Fin p, y - (a.1 : R) ∈ I := by
    simp only [← Ideal.Quotient.eq, map_natCast]
    exact ⟨fun ⟨a, e⟩ => ⟨⟨a.val, a.val_lt⟩, by rw [← e, ← map_natCast ι, ZMod.natCast_zmod_val]⟩, fun ⟨a, e⟩ => ⟨a.1, by rw [e, map_natCast]⟩⟩
  have all (y) : y ∈ B := by
    have c : IsClosed (B : Set R) := by
      convert isClosed_iUnion_of_finite fun a : Fin p => cl fg (a.1 : R) using 1
      ext y; simp [hB]
    by_contra m
    obtain ⟨K, N, ⟨q, hq⟩, H⟩ := h y _ (c.compl_mem_nhds m)
    have := hC _ _ N (B.map (Ideal.Quotient.mk K)) fun c m => ⟨P.coord c, by
      simpa using B.add_mem (x := P.coord c - (b.frame.o n R).coord c) ⟨0, (map_zero ι).trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr ⟨c, m, rfl⟩))).symm⟩ (o_mem (b := b.frame) B c), by simp⟩
    obtain ⟨z, hz, e⟩ := poly_mem N.nil_p ((Ideal.Quotient.mk K).comp f) (B.map (Ideal.Quotient.mk K)) (fun c => by
      simpa only [GPt.coord_map, hf, RingHom.comp_apply] using this c) q
    exact H z (Ideal.Quotient.eq.1 (e.trans (Ideal.Quotient.eq.2 hq))) hz
  have su : Function.Surjective ι := by rintro ⟨y⟩; exact all y
  have mx : I.IsMaximal := Ideal.Quotient.maximal_of_isField _ ((RingEquiv.ofBijective ι ⟨ι.injective, su⟩).symm.toMulEquiv.isField (Field.toIsField _))
  have e : I = oIdeal b.frame P := mx.eq_of_le ne le
  have sep (y : R) (H : ∀ K, IsNilLift b S (P.map (Ideal.Quotient.mk K)) → y ∈ K) : y = 0 := by
    by_contra m
    obtain ⟨K, N, -, l⟩ := h y _ (compl_singleton_mem_nhds m)
    exact l 0 (by simpa using H K N) rfl
  have co : IsAdicComplete I R :=
    { haus' := fun y H => sep y fun K N => by
        obtain ⟨m, l⟩ := pow_le_ker (e ▸ fg) N
        rw [← e, Ideal.mk_ker] at l
        exact l (by simpa [SModEq.zero] using H m)
      prec' := fun u H => by
        simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at H ⊢
        obtain ⟨y, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => {y | y - u m ∈ I ^ m})
          (fun m y a => by simpa using Ideal.sub_mem _ (Ideal.pow_le_pow_right m.le_succ a) (H m.le_succ)) (fun m => ⟨u m, by simp⟩)
          (cl (Submodule.FG.pow fg 0) _).isCompact fun m => cl (Submodule.FG.pow fg m) _
        exact ⟨y, fun k => sub_mem_comm_iff.1 (Set.mem_iInter.1 m k)⟩ }
  have := isNoetherianRing_of_surjective _ _ ι su
  exact ⟨⟨isNoetherianRing_of_isAdicComplete (I := I) fg, e ▸ co, fun y => e ▸ (hB y).1 (all y), sep⟩, e ▸ mx⟩

unseal 𝒴 universalLift in
variable (n b S) in
theorem good : Good b S (universalLift n b S) ∧ (oIdeal b.frame (universalLift n b S)).IsMaximal := by
  refine good_of_top (Build.toPro p (ideals n b S)) (congrFun (GPt.coord_ofCoord _))
    (pro_top p (ideals n b S) (.ofCoord MvPolynomial.X) fun _ h => h) ?_
  obtain ⟨f, e⟩ := exists_hom (nil_o (n := n) (b := b) (S := S) (R := ZMod p) (by simp))
  refine ne_top_of_le_ne_top (RingHom.ker_ne_top f) ?_
  rw [RingHom.ker, ← Ideal.map_le_iff_le_comap, oIdeal_map, e, oIdeal_le]
  simp

theorem nil_of_loc [IsLocalRing R] (h : IsLocLift b S P) (f : R →+* R') {m : ℕ} (l : maximalIdeal R ^ m ≤ RingHom.ker f) :
    IsNilLift b S (P.map f) := by
  let _ := f.toAlgebra
  have N {x} (a : x ∈ maximalIdeal R) : IsNilpotent (f x) := ⟨m, by simpa using l (Ideal.pow_mem_pow a m)⟩
  have C {u : F.G → R} (c : IsCont R u) : IsCont ℤ fun g => f (u g) := isCont_int_iff.2 ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (isCont_self_iff.1 c m g).mono fun _ a => (RingHom.sub_mem_ker_iff f).1 (l a))
  exact { h.1.map' (.id R) le_rfl f fun _ => rfl with
    cont_y := fun i k => C (h.cont_y i k), cont_e := fun j => C (h.cont_e j)
    nil_p := by simpa using N h.2
    nil := fun c => by simpa [map_o] using N (h.3 c) }

theorem Good.dense (h : Good b S P) (B : Subring R) (hB : ∀ c, P.coord c ∈ B) (m : ℕ) (y : R) : ∃ z ∈ B, y - z ∈ oIdeal b.frame P ^ m := by
  induction m generalizing y with
  | zero => exact ⟨0, B.zero_mem, by simp⟩
  | succ m ih =>
    choose z hz H using ih
    obtain ⟨a, ha⟩ := h.nat y
    obtain ⟨r, c, u, e⟩ := Submodule.mem_span_set'.1 ha
    refine ⟨a.1 + ∑ i, z (c i) * u i, add_mem (natCast_mem _ _) (sum_mem fun i _ => mul_mem (hz _) ?_), ?_⟩
    · obtain ⟨_, rfl | ⟨c, rfl⟩⟩ := u i
      exacts [natCast_mem _ _, sub_mem (hB c) (o_mem _ _)]
    · simp only [← sub_sub, ← e, ← Finset.sum_sub_distrib, smul_eq_mul, ← sub_mul, pow_succ]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (H _) (Ideal.subset_span (u i).2)

theorem exists_fg [Algebra A R] (h : IsLift b S A P) : ∃ N : Submodule A R, N.FG ∧ 1 ∈ N ∧ ∀ c, P.coord c ∈ N := by
  have m (x : R) : ∀ᶠ s : Finset R in atTop, x ∈ Submodule.span A (s : Set R) := (ev_mem x).mono fun _ a => Submodule.subset_span a
  have c {u : F.G → R} (c : IsCont A u) : ∀ᶠ s : Finset R in atTop, ∀ g, u g ∈ Submodule.span A (s : Set R) := by
    obtain ⟨_, ⟨s, rfl⟩, a, -⟩ := c
    exact (eventually_ge_atTop s).mono fun t l g => Submodule.span_mono (Finset.coe_subset.2 l) (a g)
  obtain ⟨s, o, t, y, e, k, η⟩ := ((m 1).and <| (eventually_all.2 fun j => m (P.t j)).and <|
    (eventually_all.2 fun i => eventually_all.2 fun k => c (h.cont_y i k)).and <| (eventually_all.2 fun j => c (h.cont_e j)).and <|
    ((eventually_all_finset S.primes).2 fun v _ => eventually_all.2 fun i => eventually_all.2 fun k => m (P.k v i k)).and <|
    (eventually_all_finset S.primes).2 fun v _ => eventually_all.2 fun i => m (P.η v i)).exists
  exact ⟨_, ⟨s, rfl⟩, o, coord_mem h (Submodule.zero_mem _) o t y e k η⟩

theorem exists_local [IsCNL A] [Algebra A R] [Nontrivial R] (h : IsLift b S A P) {N : Ideal R} (hN : N ≤ nilradical R) {u : Coord F n → A}
    (e : ∀ c, P.coord c - algebraMap A R (u c) ∈ N) : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (i : A →+* B) (j : B →+* R) (Q : GPt F n B),
      IsLocalHom i ∧ (∀ a, j (i a) = algebraMap A R a) ∧ IsLift b S B Q ∧ Q.map j = P := by
  obtain ⟨M, fg, o, hM⟩ := exists_fg h
  obtain ⟨s, hs, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range fun c => P.coord c - algebraMap A R (u c))).1
    (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun c => M.sub_mem (hM c) (Algebra.algebraMap_eq_smul_one (A := R) (u c) ▸ M.smul_mem _ o))))
  have sN : (s : Set R) ⊆ N := hs.trans (Set.range_subset_iff.2 e)
  let B := Algebra.adjoin A (s : Set R)
  have fin : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x m => integral_of_nil (hN (sN m))
  have mem (c) : P.coord c ∈ B := by
    simpa using B.add_mem (Algebra.span_le_adjoin A _ (sp.le (Submodule.subset_span ⟨c, rfl⟩))) (B.algebraMap_mem (u c))
  have le : B ≤ (⊥ : Subalgebra A (R ⧸ N)).comap (Ideal.Quotient.mkₐ A N) := Algebra.adjoin_le fun x m => by
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (sN m)]; exact zero_mem _
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun x => by
    obtain ⟨a, e⟩ := Algebra.mem_bot.1 ((Subalgebra.mem_comap ..).1 (le x.2))
    have nl : IsNilpotent (x - algebraMap A B a) := (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 (hN (Ideal.Quotient.eq.1 e.symm))
    refine (isUnit_or_isUnit_one_sub_self a).imp (fun u => ?_) fun u => ?_
    · simpa using nl.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
    · simpa using nl.neg.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
  have fi := RingHom.finite_algebraMap.2 fin
  have lo : IsLocalHom (algebraMap A B) := ((local_hom_TFAE _).out 1 3).2 (Ideal.le_radical.trans (radical_map_maximalIdeal fi.to_isIntegral).le)
  have q : IsLift b S A (.ofCoord fun c => (⟨_, mem c⟩ : B)) := pt_of_sep (fun _ : Unit => B.val.toRingHom) (fun _ _ e => Subtype.ext (e ())) (fun _ => h)
    fun _ c => .of_injective B.val.toLinearMap Subtype.val_injective (c ())
  exact ⟨B, _, isCNL_of_finite_of_isLocalRing _ fi, _, B.val, _, lo, fun _ => rfl, q.map' (algebraMap A B) (IsCont.jacobson_le _) (.id _) fun _ => rfl, rfl⟩

end ArtinAllFields.GaloisLifts.LiftingRing.Nil
