import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SmithLeadingTerm
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SpectraAxioms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Tate
open Function
variable {p : ℕ} {I J K κ : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

variable (p J) in
structure Per where
  j : J
  c : j ⟶ j
  pow : End.of c ^ p = 1

abbrev Per.map (e : Per p I) (u : I ⥤ J) : Per p J :=
  ⟨u.obj e.j, u.map e.c, ((u.mapEnd e.j).map_pow _ p).symm.trans ((congrArg _ e.pow).trans (map_one _))⟩

def rep (X : Cx p J) (j : J) : CategoryTheory.End j →* Module.End (ZMod p) (X.M j) :=
  ⟨⟨fun c => (X.map c).toZModLinearMap p, LinearMap.ext (X.map_id j)⟩, fun a b => LinearMap.ext (X.map_comp b a)⟩

abbrev cc (X : Cx p J) (e : Per p J) : CyclicComplex p :=
  ⟨toZ (X.isDG e.j), X.map e.c, IsAdditiveChainMap.of (f := rep X e.j e.c) (X.isHom e.c), fun x =>
    (Module.End.pow_apply (rep X e.j (.of e.c)) p x).symm.trans (by rw [← map_pow, e.pow, map_one]; rfl)⟩

section
variable {u : I ⥤ J} {X X' : Cx p I} {Y : Cx p J} {f : ∀ i, X.M i → Y.M (u.obj i)} {g : ∀ i, X.M i → X'.M i}

theorem cm (h : IsMap u X Y 0 f) (i) : IsAdditiveChainMap (f i) := .of (h.isHom i)
theorem cm' (h : IsMap (𝟭 I) X X' 0 g) (i) : IsAdditiveChainMap (g i) := cm h i
theorem cMap_of_isMap (h : IsMap u X Y 0 f) (e : Per p I) : IsEquivariantChainMap (cc X e) (cc Y (e.map u)) (f e.j) := ⟨cm h _, h.nat e.c⟩
theorem cmap' (h : IsMap (𝟭 I) X X' 0 g) (e : Per p I) : IsEquivariantChainMap (cc X e) (cc X' e) (g e.j) := cMap_of_isMap h e
def hty (h : IsNat u X Y 1 f) (e : Per p I) : EquivariantHomotopy (cc X e) (cc Y (e.map u)) := ⟨.mk' (f e.j) (h.add _), h.deg _, h.nat e.c⟩

theorem tel_of_isTelescope {z : ∀ i, X.M i → X.M i} {π} (h : IsTelescope X X' z π) (hz : IsMap (𝟭 I) X X 0 z) (i) : IsTelescopeColimit (cm' hz i).hom fun k => (cm' (h.isMap k) i).hom :=
  ⟨(h.step · i), h.surj i, (h.ker · i)⟩
end

section
variable [Field κ] {X Y Z W : Cx p (I × SingleObj κˣ)} {N : Cx p (J × SingleObj κˣ)} {u : I ⥤ J}

def defect (X : Cx p (I × SingleObj κˣ)) (j) (a b c : κˣ) (x : X.M j) : X.M j := act X j a x + act X j b x - act X j c x

theorem cm_defect (X : Cx p (I × SingleObj κˣ)) (j a b c) : IsAdditiveChainMap (defect X j a b c) :=
  IsAdditiveChainMap.of (f := rep X j _ + rep X j _ - rep X j _) (((X.isHom _).add (X.isHom _)).sub (X.isHom _))

theorem defect_nat {e f} (h : IsNat (ix κˣ u) X N e f) (j a b c x) : f j (defect X j a b c x) = defect N _ a b c (f j x) := by
  have k (a) : f j (act X j a x) = act N _ a (f j x) := (h.nat _ x).trans (congrArg (N.map · _) (Prod.ext (u.map_id _) rfl))
  rw [defect, h.map_sub, h.add, k, k, k]; rfl

theorem defect_nat' {e} {f : ∀ j, X.M j → Y.M j} (h : IsNat (𝟭 _) X Y e f) (j a b c x) : f j (defect X j a b c x) = defect Y j a b c (f j x) :=
  defect_nat (u := 𝟭 I) h j a b c x

theorem isMod_sub (m : IsMod N) {f} (h : IsMap (ix κˣ u) X N 0 f) (inj : ∀ j x, d x = 0 → cl (f j x) = 0 → cl x = 0) : IsMod X :=
  ⟨fun j a b c e x z => cl_zero.1 (inj j (defect X j a b c x) ((cm_defect X j a b c).cyc z) (by rw [defect_nat h.1]; exact cl_zero.2 (m.add _ a b c e _ ((cm h j).cyc z)))),
    m.bounded.imp fun _ k n l j x mx z => cl_zero.1 (inj j x z (cl_zero.2 (k n l _ _ ((cm h j).mem mx) ((cm h j).cyc z))))⟩

theorem isMod_of_quasiIso (m : IsMod X) {f : ∀ j, X.M j → Y.M j} (h : IsMap (𝟭 _) X Y 0 f) (q : ∀ j, IsQuasiIsomorphism (f j)) : IsMod Y := by
  refine ⟨fun j a b c e y z => (cl_zero (x := defect Y j a b c y)).1 ?_, m.bounded.imp fun _ k n l j y my z => cl_zero.1 ?_⟩
  · obtain ⟨x, w, z, k⟩ := (q j).surj y z
    rw [← (cm_defect Y j a b c).congr (cl_eq.2 ⟨w, k⟩), ← defect_nat' h.1]
    exact (cm' h j).bd (cl_zero.2 (m.add j a b c e x z))
  · obtain ⟨x, mx, z, e⟩ := (cm' h j).surj (toZ (X.isDG j)) (toZ (Y.isDG j)) (q j) my z
    exact e.symm.trans ((cm' h j).bd (cl_zero.2 (k n l j x mx z)))

theorem defect_pow [Fact p.Prime] (j a b c) : defect X j (a ^ p) (b ^ p) (c ^ p) = (defect X j a b c)^[p] := by
  let ρ : κˣ →* Module.End (ZMod p) (X.M j) := (rep X j).comp ⟨⟨fun a => (𝟙 j.1, a), rfl⟩, fun _ _ => Prod.ext (Category.id_comp _).symm rfl⟩
  have : CharP (MonoidAlgebra (ZMod p) κˣ) p := charP_of_injective_algebraMap' (ZMod p) p
  have k := congrArg (MonoidAlgebra.lift (ZMod p) _ _ ρ) (sub_pow_char (R := MonoidAlgebra (ZMod p) κˣ) (p := p)
    (MonoidAlgebra.of _ _ a + MonoidAlgebra.of _ _ b) (MonoidAlgebra.of _ _ c))
  rw [add_pow_char] at k
  simp only [map_pow, map_sub, map_add, MonoidAlgebra.lift_of] at k
  simp only [← map_pow] at k
  exact (congrArg DFunLike.coe k.symm).trans (Module.End.coe_pow _ p)

variable {f : ∀ j, X.M j → Y.M j} {g : ∀ j, X.M j → Z.M j} {f' : ∀ j, Y.M j → W.M j} {g' : ∀ j, Z.M j → W.M j} {t : ∀ j, X.M j → W.M j}
  (h : IsPush X Y Z W f g f' g' t) (hf : IsMap (𝟭 _) Y W 0 f') (hg : IsMap (𝟭 _) Z W 0 g')
include h hf hg

theorem push_surj (j n w) (m : w ∈ DifferentialGrading.X n) : ∃ x ∈ DifferentialGrading.X (n - 1), ∃ y ∈ DifferentialGrading.X n, ∃ z ∈ DifferentialGrading.X n, t j x + f' j y + g' j z = w := by
  obtain ⟨x, y, z, rfl⟩ := h.surj j w
  have D (X : Cx p (I × SingleObj κˣ)) := toZ (X.isDG j)
  refine ⟨_, (D X).part_mem _ x, _, (D Y).part_mem _ y, _, (D Z).part_mem _ z, ?_⟩
  have : t j _ = (D W).part _ (t j x) := Deg.map_part (f := AddMonoidHom.mk' (t j) (h.isNat.add j)) (h.isNat.deg j) (D X) (D W) (n - 1) x
  rw [this, sub_add_cancel, (cm' hf j).part _ (D W), (cm' hg j).part _ (D W), ← map_add, ← map_add, (D W).part_self m]

theorem isMod_push [hp : Fact p.Prime] [CharP κ p] [PerfectRing κ p] (mX : IsMod X) (mY : IsMod Y) (mZ : IsMod Z) : IsMod W := by
  have F := cm' hf
  have G := cm' hg
  have neg (j x) : t j (-x) = -t j x := h.isNat.map_neg j x
  have c₁ (j x y z) (c : d (t j x + f' j y + g' j z) = 0) : d x = 0 := neg_eq_zero.1 (h.inj j (-d x) (f j x + d y) (d z - g j x) (by
    rw [← c, neg, (F j).add, (G j).sub, map_add, map_add, (F j).comm, (G j).comm, eq_sub_of_add_eq (h.htpy j x).symm]; abel)).1
  have c₂ (j y z) (c : d (f' j y + g' j z) = 0) : d y = 0 ∧ d z = 0 := (h.inj j 0 _ _ (by
    rwa [show t j 0 = 0 from h.isNat.map_zero j, zero_add, ← (F j).comm, ← (G j).comm, ← map_add])).2
  have red (j x y z) (c : d (t j x + f' j y + g' j z) = 0) : (∃ v, d v = x) →
      ∃ y' z' w, (d y' = 0 ∧ d z' = 0) ∧ t j x + f' j y + g' j z = f' j y' + g' j z' + d w := by
    rintro ⟨v, rfl⟩
    have e : t j (d v) + f' j y + g' j z = f' j (y + f j v) + g' j (z - g j v) + d (-t j v) := by
      rw [map_neg, eq_sub_of_add_eq (h.htpy j v).symm, (F j).add, (G j).sub]; abel
    exact ⟨_, _, _, c₂ j _ _ (by rwa [e, map_add, (W.isDG j).dd, add_zero] at c), e⟩
  constructor
  · intro j a b c e w cw
    have root (a : κˣ) : ∃ b : κˣ, b ^ p = a := ⟨Units.mapEquiv (frobeniusEquiv κ p).symm.toMulEquiv a, Units.ext (frobeniusEquiv_symm_pow_p κ p a)⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, c, rfl⟩ := root a, root b, root c
    have e : (a + b : κ) = c := frobenius_inj κ p ((add_pow_char _ _ _).trans e)
    have δ := cm_defect W j a b c
    refine (cl_zero (x := defect W j _ _ _ w)).1 ?_
    rw [defect_pow, congrArg (Nat.iterate (defect W j a b c)) (Nat.sub_add_cancel hp.out.two_le).symm, iterate_succ_apply, iterate_succ_apply]
    refine (δ.iterate _).bd ?_
    obtain ⟨x, y, z, rfl⟩ := h.surj j w
    have cw' := δ.cyc cw
    rw [δ.add (t j x + _), δ.add (t j x), ← defect_nat' h.isNat, ← defect_nat' hf.1, ← defect_nat' hg.1] at cw' ⊢
    obtain ⟨y, z, w, cy, k⟩ := red j _ _ _ cw' (mX.add j a b c e x (c₁ j _ _ _ cw))
    rw [k, δ.add, δ.add, ← δ.comm, ← defect_nat' hf.1, ← defect_nat' hg.1, map_add, map_add, cl_d, defect, defect,
      (F j).bd (cl_zero.2 (mY.add j a b c e y cy.1)), (G j).bd (cl_zero.2 (mZ.add j a b c e z cy.2)), add_zero, add_zero]
  obtain ⟨⟨a, bX⟩, ⟨b, bY⟩, c, bZ⟩ := mX.bounded, mY.bounded, mZ.bounded
  refine ⟨a + b + c + 1, fun n l j w m cw => cl_zero.1 ?_⟩
  have D (X : Cx p (I × SingleObj κˣ)) := toZ (X.isDG j)
  obtain ⟨x, mx, y, -, z, -, rfl⟩ := push_surj h hf hg j n w m
  obtain ⟨y, z, w, cy, k⟩ := red j _ _ _ cw (bX _ (by omega) j x mx (c₁ j _ _ _ cw))
  have := (D W).d_part (n + 1) w
  rw [add_sub_cancel_right] at this
  rw [← (D W).part_self m, k]
  simp only [map_add, ← this, cl_d, ← (F j).part (D Y), ← (G j).part (D Z), add_zero,
    (F j).bd (cl_zero.2 (bY n (by omega) j _ ((D Y).part_mem n y) (by rw [(D Y).d_part, cy.1, map_zero]))),
    (G j).bd (cl_zero.2 (bZ n (by omega) j _ ((D Z).part_mem n z) (by rw [(D Z).d_part, cy.2, map_zero])))]
end

theorem Short.exactAt {X : CyclicComplex p} {b} (s : Short X b) {n : ℤ} (l : b < n) : ExactAt X n :=
  s.elim fun t e x m c => ⟨t.h x, by simpa [c] using e n l x m⟩

structure Smith {S N V M F : CyclicComplex p} (σ : S → N) (dn : V → N) (up : V → M) {ε z} (hε : IsEquivariantChainMap F M ε) (hz : IsEquivariantChainMap F F z) : Prop where
  triv : Br S (.id S)
  short : ∃ a b, Short N a ∧ Short V b ∧ Short M b
  br : ∃ (V₀ : Type) (_ : AddCommGroup V₀) (_ : DifferentialGrading V₀) (rV : V →+ V₀) (r : M →+ N) (aug : V₀ → N) (z₀ : N → N), IsBrauerMap V rV (.id N) dn aug ∧
    IsBrauerMap V rV r up aug ∧ IsQuasiIsomorphism aug ∧ Sect z₀ σ ∧ ∀ n a v x, Lead M r a (hε.map n v) x → Lead M r a (hε.map n (hz.map n v)) (z₀ x)

theorem Smith.link {S N V M F T P W : CyclicComplex p} {σ dn up ε z ρ l f g} {π : ℕ → F → T} {hε : IsEquivariantChainMap F M ε} {hz : IsEquivariantChainMap F F z} (h : Smith σ dn up hε hz)
    (hσ : IsEquivariantChainMap S N σ) (hd : IsEquivariantChainMap V N dn) (hu : IsEquivariantChainMap V M up) (hπ : ∀ k, IsEquivariantChainMap F T (π k)) (hρ : IsEquivariantChainMap P V ρ) (hl : IsEquivariantChainMap P F l) (hf : IsEquivariantChainMap N W f)
    (hg : IsEquivariantChainMap T W g) (qε : IsQuasiIsomorphism ε) (qρ : IsQuasiIsomorphism ρ) (tel : IsTelescopeColimit hz.hom fun k => (hπ k).hom) (s : EquivariantHomotopy P M) (es : ∀ x, up (ρ x) - ε (l x) = d (s.h x) + s.h (d x))
    (t : EquivariantHomotopy P W) (et : ∀ x, f (dn (ρ x)) - g (π 0 (l x)) = d (t.h x) + t.h (d x))
    (surj : ∀ n, ∀ w ∈ DifferentialGrading.X n, ∃ x ∈ DifferentialGrading.X (n - 1), ∃ y ∈ DifferentialGrading.X n, ∃ z ∈ DifferentialGrading.X n, t.h x + f y + g z = w)
    (inj : ∀ x y z, t.h x + f y + g z = 0 → x = 0 ∧ y = 0 ∧ z = 0) : ∃ b, ∀ n ≥ b, Bijective (hg.map n) ∧ Bijective ((hσ.trans hf).map n) := by
  obtain ⟨a, b, sN, sV, sM⟩ := h.short
  obtain ⟨V₀, _, _, rV, r, aug, z₀, kd, ku, q, sect, diag⟩ := h.br
  refine ⟨a + b + b + 3, fun n le => ?_⟩
  have bd (m) (l : m ≥ n - 1) : Bijective (hd.map m) := kd.bijective hd q sV sN (by omega)
  have bu : Bijective (hu.map n) := ku.bijective hu q sV sM (by omega)
  have bg : Bijective (hg.map n) := (hρ.trans hd).bijective_push (hl.trans (hπ 0)) hf hg t et surj inj fun m l => by
    rw [funext (hρ.map_trans hd)]; exact (bd m l).comp (hρ.bijective_map_of_quasiIso qρ m)
  replace bd := bd n (by omega)
  obtain ⟨e, he⟩ : ∃ e : F.H n ≃+ N.H n, ∀ v w, hu.map n w = hε.map n v → e v = hd.map n w :=
    ⟨((AddEquiv.ofBijective _ (hε.bijective_map_of_quasiIso qε n)).trans (AddEquiv.ofBijective _ bu).symm).trans (.ofBijective _ bd),
      fun v w k => congrArg (hd.map n) ((AddEquiv.ofBijective _ bu).symm_apply_eq.2 k.symm)⟩
  have ex : ExactAt N n := sN.exactAt (by omega)
  have := h.triv.triangular kd.tgt (fun x m c => cl_zero.1 (sect.inj 0 x c (cl_zero.2 (ex _ (hσ.mem m) (hσ.cyc c))))) ex hσ sect e (hz.tel hπ tel n)
    fun a v x L => by
      obtain ⟨⟨w, k⟩, w', k'⟩ := bu.2 (hε.map n v), bu.2 (hε.map n (hz.map n v))
      rw [he _ _ k] at L
      obtain ⟨y, L, c⟩ := kd.lead hd q bd.1 L
      have L := diag n a v x (k ▸ (L.map hu ku).congr c)
      rw [← k'] at L
      obtain ⟨y, L, c⟩ := ku.lead hu q bu.1 L
      exact he _ _ k' ▸ (L.map hd kd).congr c
  refine ⟨bg, cast (congrArg Bijective (funext fun v => ?_)) (bg.comp this)⟩
  obtain ⟨w, k : hd.map n (hρ.map n w) = _⟩ := (bd.comp (hρ.bijective_map_of_quasiIso qρ n)).2 (hσ.map n v)
  have sq := (hρ.trans hd).square hf (hl.trans (hπ 0)) hg t et w
  rw [hρ.map_trans hd, hl.map_trans (hπ 0)] at sq
  rw [hσ.map_trans hf, Function.comp_apply, ← k, sq, ← he _ _ (hρ.square hu hl hε s es w), e.symm_apply_apply]

variable [Fact p.Prime] [StableData p] [Stable p] [StableOps p] [Field κ] [CharP κ p] [PerfectRing κ p]

structure Splitting {F : Cx p J} (a : Lift F) (z : ∀ j, F.M j → F.M j) where
  (T S : Cx p J)
  t : Lift T
  s : Lift S
  π : ℕ → ∀ j, F.M j → T.M j
  σ : ∀ j, S.M j → F.M j
  tel : IsTelescope F T z π
  sph_π : Sph (𝟭 J) a t 0 (π 0)
  sph_σ : Sph (𝟭 J) s a 0 σ
  qis : ∀ j, IsQuasiIsomorphism fun x => π 0 j (σ j x)

variable (κ) in
abbrev per (c : ∀ i : I, i ⟶ i) (hc : ∀ i, End.of (c i) ^ p = 1) (i : I) : Per p (I × SingleObj κˣ) :=
  ⟨(i, .star _), (c i, 𝟙 _), (Per.map ⟨i, c i, hc i⟩ (Prod.sectL I (SingleObj.star κˣ))).pow⟩

theorem tied {c : ∀ i : I, i ⟶ i} (hc : ∀ i, End.of (c i) ^ p = 1) {u₀ : I ⥤ K} {u : I ⥤ J} {S N : Cx p (K × SingleObj κˣ)} {V : Cx p (I × SingleObj κˣ)}
    {M : Cx p (J × SingleObj κˣ)} {s : Lift S} {n : Lift N} {v : Lift V} {m : Lift M} (R : M.Res) {z} (sp : Splitting (m.res R) z)
    {σ : ∀ j, S.M j → N.M j} {dn up} (hσ : Sph (𝟭 _) s n 0 σ) (hd : Sph (ix κˣ u₀) v n 0 dn) (hu : Sph (ix κˣ u) v m 0 up) (hz : IsMap (𝟭 _) R.P R.P 0 z)
    (mN : IsMod N) (mV : IsMod V) (mS : IsMod sp.S)
    (sm : ∀ i, letI e := per κ c hc i; Smith (S := cc S (e.map (ix κˣ u₀))) (N := cc N (e.map (ix κˣ u₀))) (V := cc V e) (σ _) (dn e.j) (up e.j)
      (cmap' R.isMap (e.map (ix κˣ u))) (cmap' hz _)) : Tied c u₀ u s sp.s := by
  obtain ⟨P⟩ := V.nonempty_res
  obtain ⟨l, ml, nl⟩ := P.free.exists_lift (u := ix κˣ u) (e := 0) R.isMap R.qis (hu.pre (n := 0) (v.sph_res P)).isMap
  have sl : Sph (ix κˣ u) (v.res P) (m.res R) 0 l :=
    (m.sph_res R).cancel_target (n := 0) R.qis ml ((hu.pre (n := 0) (v.sph_res P)).of_null (nl.neg.congr fun _ _ => neg_sub _ _))
  obtain ⟨W, w, f, g, t, push, sf, sg⟩ := StableOps.push P.free (sph_comap_iff.2 (hd.pre (v.sph_res P))) (sph_comap_iff.2 (sl.post sp.sph_π))
  obtain ⟨k, nk, ek⟩ := nl
  have sT := sp.sph_σ.post (n := 0) sp.sph_π
  have key (i) := letI e := per κ c hc i
    (sm i).link (T := cc sp.T (e.map (ix κˣ u))) (W := cc W e) (cmap' hσ.isMap _) (cMap_of_isMap hd.isMap e) (cMap_of_isMap hu.isMap e) (fun k => cmap' (sp.tel.isMap k) _)
      (cmap' P.isMap e) (cMap_of_isMap ml e) (cmap' sf.isMap e) (cmap' sg.isMap e) (R.qis _) (P.qis _) (tel_of_isTelescope sp.tel hz _) (hty nk e) (ek e.j)
      (hty push.isNat e) (push.htpy e.j) (push_surj push sf.isMap sg.isMap e.j) (push.inj e.j)
  refine ⟨W, w, isMod_push push sf.isMap sg.isMap (isMod_sub (u := 𝟭 I) mV P.isMap fun j _ c => ((cm' P.isMap j).inj₀ (P.qis j) c).1)
    (isMod_sub mN (.comap N _) fun _ _ _ => id) (isMod_sub (isMod_of_quasiIso mS sT.isMap sp.qis) (.comap sp.T _) fun _ _ _ => id),
    ⟨_, _, _, _, s.sph_comap _, fun _ => quasiIso_id, (hσ.comap (ix κˣ u₀)).post sf, fun i => (key i.1).imp fun b h n l => IsEquivariantChainMap.borelIso _ (h n l).2⟩,
    _, _, _, _, sp.s.sph_comap _, fun _ => quasiIso_id, (sT.comap (ix κˣ u)).post sg, fun i => (key i.1).imp fun b h n l => ?_⟩
  have a := cmap' (sT.comap (ix κˣ u)).isMap (per κ c hc i.1)
  refine (a.trans (cmap' sg.isMap _)).borelIso ?_
  rw [funext (a.map_trans (cmap' sg.isMap _))]
  exact (h n l).1.comp (a.bijective_map_of_quasiIso (sp.qis _) n)

end Tate

end ArtinAllFields.SphereSpectrum.Pat
