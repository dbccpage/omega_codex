import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.OrderAlongArc
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Nonvanishing

namespace ArtinSoluble.C
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T : Set (Place p)} {w : Place p}

theorem exists_ample (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) :
    ∃ T, S ⊆ T ∧ Ample K.toSubgroup T ∧ ∀ w ∈ T \ S, w.IsDeep K := by
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  obtain ⟨l₀, g, hg, hl⟩ := Lev.exists_dir_epsKer hp hK (isLevel_pPlaces _)
  have rich : Aux.Rich K {g | l₀ (cl K.toSubgroup _ g) ≠ 1} := by
    refine (Aux.Generates.compl (M := (l₀.comp (toCl _ _)).toMonoidHom.ker.map K.toSubgroup.subtype) fun h => ?_).mono
      fun x a b e => a ⟨⟨x, b.1⟩, (cl_of_mem b.1 ▸ e :), rfl⟩
    obtain ⟨x, hx, e⟩ := h ⟨g.2, hg⟩
    exact hl (Subtype.ext e ▸ hx)
  obtain ⟨Q, a, d, ho⟩ := Aux.exists_onto hp hc hS rich
  have h1 := hS.union a.primeSet
  obtain ⟨Q₁, a₁, d₁, u₁⟩ := Aux.exists_uniform hp hc h1 rich
  have h2 := h1.union a₁.primeSet
  obtain ⟨Q₂, a₂, d₂, u₂⟩ := Aux.exists_uniform hp hc h2 rich
  have hT := h2.union a₂.primeSet
  have sub : S ∪ Q ⊆ S ∪ Q ∪ Q₁ ∪ Q₂ := fun w h => .inl (.inl h)
  have fr {T X} (hT : IsLevel K T) (a : Aux.IsAux K T {g | l₀ (cl K.toSubgroup _ g) ≠ 1} X) {w} (hw : w ∈ X) (S) (hS : IsLevel K S) :
      ∃ (φ : K.toSubgroup) (l : Dir p (Cl K.toSubgroup S)), (w.IsFrob K φ ∧ l (toCl _ S φ) ≠ 1) ∧
        ∀ x : K.toSubgroup, ↑x ∈ w.I → l (toCl _ S x) = 1 := by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨b, hb, -, e⟩ := a.cl_frob hw hφ
    obtain ⟨l, hl⟩ := Lev.descend (S := S) l₀ fun w h _ => hS.pPlaces_subset h
    exact ⟨⟨φ, hφ.mem⟩, l, ⟨hφ, by rwa [hl, ← cl_coe, e _ hT.pPlaces_subset]⟩, fun x hx => by
      rw [hl, toCl_inertia (a.isMoving hw).not_mem_pPlaces hx, map_one]⟩
  have new {w} (hw : w ∈ S ∪ Q ∪ Q₁ ∪ Q₂) (hn : w ∉ S) := hw.elim (fun h => h.elim
    (fun h => And.intro (d w (h.resolve_left hn)) (fr hS a (h.resolve_left hn))) fun h => ⟨d₁ w h, fr h1 a₁ h⟩)
    fun h => ⟨d₂ w h, fr h2 a₂ h⟩
  refine ⟨_, fun w h => sub (.inl h), ⟨hT, fun S' hS' lt => ?_, fun w hw big => ?_⟩, fun w h => (new h.1 h.2).1⟩
  · by_cases hQ : Q ⊆ S'
    · obtain ⟨w, hw⟩ := Set.exists_of_ssubset lt
      refine ⟨w, hw, ?_⟩
      by_cases hwS : w ∈ S
      · obtain ⟨φ, hφ⟩ := w.exists_isFrob K
        obtain ⟨F, hF⟩ := ho.frob_basis (fun _ : Unit => w) _ (fun _ => hφ) (fun _ => hwS) (fun _ _ _ _ _ => rfl) hQ
        exact ⟨⟨φ, hφ.mem⟩, (IsFiniteZpModule.coord ()).comp F, hφ, by rw [← cl_coe, ContinuousMonoidHom.comp_toFun, hF ()]; simp⟩
      · exact Exists₂.imp (fun _ _ => And.left) ((new hw.1 hwS).2 S' hS')
    · obtain ⟨w, hw, hn⟩ := Set.not_subset.1 hQ
      exact ⟨w, ⟨sub (.inr hw), hn⟩, Exists₂.imp (fun _ _ => And.left) (fr hS a hw S' hS')⟩
  by_cases hwS : w ∈ S
  · obtain ⟨l, m, H⟩ := Lev.exists_pair hS.toIsPrimeSet ho (fun w h => sub (.inl h)) fun w h => sub (.inr h)
    obtain ⟨h, hh, -, e⟩ := (H w hwS).1
    obtain ⟨g, hg, e1, e2⟩ := (H w hwS).2 big
    exact ⟨g, h, hg, hh, l, m, by simp [e1], e2, by simp [e]⟩
  obtain ⟨φ, m, ⟨hφ, e⟩, hI⟩ := (new hw hwS).2 _ hT
  obtain ⟨q, rfl, hq⟩ := (new hw hwS).1.1.exists_marked K
  obtain ⟨X, hX, F, hF⟩ : ∃ X ⊆ S ∪ Q ∪ Q₁ ∪ Q₂, ∃ F : Dir p (Cl K.toSubgroup (X ∪ q.w.prime K)), F (cl K.toSubgroup _ q.τ) = .ofAdd 1 := by
    by_cases h : q.w ∈ Q₁
    · exact ⟨Q₂, fun _ => .inr, u₂ q ⟨hq, (new hw hwS).1⟩ (Set.disjoint_left.1 a₂.disjoint (.inr h))⟩
    · exact ⟨Q₁, fun _ h => .inl (.inr h), u₁ q ⟨hq, (new hw hwS).1⟩ h⟩
  obtain ⟨τI, τK⟩ := Subgroup.mem_inf.1 hq.isTau.1
  obtain ⟨l, hl⟩ := Lev.descend F fun w h _ => h.elim (hX ·) fun ⟨g, hg, e⟩ => e ▸ hT.stable g hg _ hw
  exact ⟨⟨_, τK⟩, φ, q.w.I_le_D τI, hφ.mem_D, l, m, by rw [hl, ← cl_coe, hF]; simp, hI _ τI, e⟩

theorem finite_ker (hT : IsLevel K T) (hw : w ∉ pPlaces p) (hd : ¬ w.IsDeep K) :
    Finite (Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T) (t := w.prime K))).toMonoidHom.ker := by
  have := Lev.zpFinite hT.toIsPrimeSet
  obtain ⟨n, q, -, -, hq⟩ := IsFiniteZpModule.exists_torus (Cl K.toSubgroup T)
  refine .of_injective _ (Subgroup.inclusion_injective (K := CommGroup.torsion _) fun x hx => (hq x).2 (funext fun i => ?_))
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
  obtain ⟨l, hl⟩ := Lev.descend (S := T \ w.prime K) ((IsFiniteZpModule.coord i).comp q) fun v a b => ⟨a, Lev.not_mem_prime hw hd b⟩
  change Cl.map _ _ _ = 1 at hx
  rw [← cl_coe, Cl.map_cl _ _ g.2, cl_coe] at hx
  exact (hl g).symm.trans (hx ▸ map_one l)

theorem Ample.sdiff (hT : Ample K.toSubgroup T) (hw : w ∉ pPlaces p) (hd : ¬ w.IsDeep K) :
    Ample K.toSubgroup (T \ w.prime K) := by
  have st := (w.isPrimeSet_prime K.toSubgroup).stable
  have hU := hT.level.toIsPrimeSet.diff st
  refine ⟨⟨hU, fun v h => ⟨hT.level.pPlaces_subset h, Lev.not_mem_prime hw hd (.inl h)⟩⟩, fun S hS lt => ?_, fun v hv big => ?_⟩
  · obtain ⟨v, hv, φ, l, hφ, e⟩ := hT.reach _ (hS.union (hT.level.toIsPrimeSet.diff hU.stable))
      ⟨Set.union_subset (fun v h => (lt.1 h).1) fun v h => h.1, fun h => lt.2 fun v a => (h a.1).resolve_right (·.2 a)⟩
    obtain ⟨l', hl⟩ := Lev.descend (S := S) l fun v a b => a.resolve_right fun c => c.2 ⟨c.1, Lev.not_mem_prime hw hd b⟩
    exact ⟨v, ⟨by_contra fun h => hv.2 (.inr ⟨hv.1, h⟩), fun h => hv.2 (.inl h)⟩, φ, l', hφ, by rwa [hl]⟩
  · obtain ⟨g, h, hg, hh, l, m, e⟩ := hT.pair v hv.1 big
    choose F hF using fun l => Lev.descend (T := T) (S := T \ w.prime K) l fun v a b => ⟨a, Lev.not_mem_prime hw hd b⟩
    exact ⟨g, h, hg, hh, F l, F m, by simpa only [hF] using e⟩

theorem exists_two_directions_ordinary (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) :
    ∃ (T : Set (Place p)) (l m : Dir p (Cl K.toSubgroup T)), IsLevel K T ∧ (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧
      (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ m (toCl _ T g) = .ofAdd 1) ∧
      ∀ D ∈ insert (epsKer p) (Place.D '' pPlaces p), ∃ g h : K.toSubgroup, ↑g ∈ D ∧ ↑h ∈ D ∧
        l (toCl _ T g) = .ofAdd 1 ∧ m (toCl _ T g) = 1 ∧ m (toCl _ T h) = .ofAdd 1 := by
  obtain ⟨T, l, m, hT, hd, -, h1, h2⟩ := Lev.exists_torus hp hK hS
  exact ⟨T, l, m, hT, hd, h1, fun D hD => Exists₂.imp (by tauto) (h2 D hD)⟩

variable (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]

omit [Algebra ℤ_[p] W] in
theorem Lev.isRep (T : Set (Place p)) [IsFiniteZpModule p (Cl K.toSubgroup T)] :
    (MatRep.ofChar (universalChar W K.toSubgroup T)).IsRep (Iwasawa W (Cl K.toSubgroup T)) T := by
  refine (MatRep.IsRep.one (PComplete.mem_maximalIdeal p _)).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar (Cl K.toSubgroup T) _ (PComplete.mem_maximalIdeal p W) n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

theorem exists_primitive (hp : p ≠ 2) (hK : K ≤ E.E) :
    ∃ T : Set (Place p), IsLevel K T ∧ (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧ Iwasawa.IsPrimitive (xi W E K T) := by
  obtain ⟨S, l, m, hS, hd, hn, -, H⟩ := Lev.exists_torus hp hK (isLevel_pPlaces _)
  obtain ⟨g, h, hg, hh, e1, e2, e3, e4⟩ := H _ (.inl rfl)
  have := Iwasawa.charP_residueField W (Fact.out : p.Prime)
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have dense : DenseRange fun n : ℕ × ℕ =>
      ((.ofAdd 1, 1) ^ n.1 * (1, .ofAdd 1) ^ n.2 : Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) := by
    simp only [Prod.pow_mk, Prod.mk_mul_mk, one_pow, mul_one, one_mul, ← ofAdd_nsmul, nsmul_one]
    exact (PadicInt.denseRange_natCast (p := p)).prodMap (PadicInt.denseRange_natCast (p := p))
  obtain ⟨T, hT, -, h1, h2⟩ := MatRep.exists_not_isNilpotent_Xi (F := IsLocalRing.ResidueField W) (X := ∅) hp hK hS
    (by simp) 1 (.const 1) (fun _ _ => rfl) (l.prod m)
    (fun v hv => (hn v hv).elim fun x hx => ⟨x, ⟨hx.1, x.2⟩, by rw [cl_coe]; exact hx.2⟩)
    (fun γ => by
      obtain ⟨x, hx, e⟩ := closure_minimal (Set.range_subset_iff.2 fun n : ℕ × ℕ => by
        refine ⟨g ^ n.1 * h ^ n.2, by simp [mem_epsKer.1 hg, mem_epsKer.1 hh], ?_⟩
        change (l (toCl _ _ _), m (toCl _ _ _)) = _
        simp [e1, e2, e3, e4])
        ((isClosed_eq (Aux.AuxiliaryPrimeExistence₃.continuous_eps (K := K)) (continuous_const (y := 1))).isCompact.image
          ((l.prod m).comp (toCl _ _)).continuous).isClosed (dense γ)
      exact ⟨x, Units.ext hx, rfl, by rw [cl_coe]; exact e⟩)
    (fun a => by
      have lin (x) : (a x).toAdd = x.1.toAdd * (a (.ofAdd 1, 1)).toAdd + x.2.toAdd * (a (1, .ofAdd 1)).toAdd := by
        refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun n => ?_
        rw [map_mul, map_pow, map_pow]; simp
      by_cases e : a (.ofAdd 1, 1) = 1
      · exact ⟨_, by simp, e⟩
      · exact ⟨((a (1, .ofAdd 1))⁻¹, a (.ofAdd 1, 1)), by simp [e], toAdd_eq_zero.1 (by rw [lin]; simp [mul_comm])⟩)
  refine ⟨T, hT, fun w hw => (em (w ∈ S)).elim (fun h => hd w ⟨h, hw.2⟩) fun h => (h1 w ⟨hw.1, h⟩).1, fun e => h2 ?_⟩
  have := Lev.zpFinite hT.toIsPrimeSet
  obtain ⟨u, hu⟩ := ((Lev.isRep W T).selmerDetGenerator_localHom (.xi hK hT) (Iwasawa.mapCoeff _ (IsLocalRing.residue W))).symm
  convert hu ▸ (Commute.all _ _).isNilpotent_mul_right (y := u.1) e using 1
  refine congrArg (MatRep.selmerDetGenerator _ · _ _) (MonoidHom.ext fun x => Matrix.ext fun _ _ => ?_)
  simp [universalChar]

theorem exists_exact_order [IsDomain W] [CharZero W] (hp : p ≠ 2) (hK : K ≤ E.E) :
    ∃ (T : Set (Place p)) (l : Dir p (Cl K.toSubgroup T)), IsLevel K T ∧ (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧
      ¬ PowerSeries.X ^ nPrimes K.toSubgroup (T \ E.P) ∣ ser (Iwasawa.aug W _) l (xi W E K T) := by
  obtain ⟨T, k, hT, hd, hk, rigid⟩ := Lev.exists_rigid hp hK
  obtain ⟨d, d0, l, hl⟩ := hk.scale
  refine ⟨T, l, hT, hd, ?_⟩
  have := Lev.zpFinite hT.toIsPrimeSet
  have : CA.IsCNL ℤ_[p] := {}
  have hb := IsBalanced.xi hK hT
  have loc (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] : IsLocalHom (ser (Iwasawa.aug W _) l) :=
    ⟨fun x h => (Iwasawa.isUnit_iff x).2 (by simpa only [constantCoeff_ser] using h.map PowerSeries.constantCoeff)⟩
  have : IsLocalHom (algebraMap ℤ_[p] W) := ⟨fun x h => by_contra fun e => PComplete.mem_maximalIdeal p W
    (isUnit_of_dvd_unit (by simpa using map_dvd (algebraMap ℤ_[p] W) ((PadicInt.norm_lt_one_iff_dvd x).1 (PadicInt.mem_nonunits.1 e))) h)⟩
  have hρ := (Lev.isRep (K := K) ℤ_[p] T).localHom (ser (Iwasawa.aug _ _) l)
  obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hb
  obtain ⟨r, v, hv⟩ := hb.isPrimeSet.exists_reps
  have card : nPrimes K.toSubgroup (T \ E.P) = r := by
    have : Place.prime K.toSubgroup '' (T \ E.P) = Set.range fun i => (v i).prime K :=
      Set.Subset.antisymm (Set.image_subset_iff.2 fun w hw => by exact (hv.surj w hw).imp fun i h => (Place.prime_eq_of_mem h).symm)
        (Set.range_subset_iff.2 fun i => ⟨_, hv.mem i, rfl⟩)
    rw [nPrimes, this, Set.ncard_range_of_injective, Nat.card_fin]
    exact fun i j e => (e.ge ((v j).mem_prime_self _)).elim fun g h => hv.inj i j g h.1 h.2
  rcases r with _ | r
  · exact (hv.surj _ (hb.lower E.nonempty_Pbar.some_mem)).choose.elim0
  obtain ⟨j, hj, ne⟩ := rigid.coeff_ne_zero (fun g => by simp) d0 (fun g => by simp [coeff_bin, hl]) hb.stable hv P
  have a1 := (Lev.isRep W T).selmerDetGenerator_localHom hb (ser (Iwasawa.aug W _) l)
  have a2 := (hρ.selmerDetGenerator_localHom hb (PowerSeries.map (algebraMap ℤ_[p] W))).trans
    ((Ideal.span_singleton_eq_span_singleton.1 ((hρ.span_selDet hb).trans P.symbolIdeal_eq)).map (PowerSeries.map _))
  have a3 := a1.symm.trans ((Associated.of_eq (congrArg (MatRep.selmerDetGenerator _ · _ _)
    (MonoidHom.ext fun x => Matrix.ext fun _ _ => by ext; simp [coeff_bin]))).trans a2)
  intro h
  have := PowerSeries.X_pow_dvd_iff.1 (h.trans a3.dvd) j (by omega)
  rw [PowerSeries.coeff_map, PadicInt.unitCoeff_spec ne, map_mul, ((Units.isUnit _).map _).mul_right_eq_zero] at this
  simp [(Fact.out : p.Prime).ne_zero] at this

end ArtinSoluble.C
