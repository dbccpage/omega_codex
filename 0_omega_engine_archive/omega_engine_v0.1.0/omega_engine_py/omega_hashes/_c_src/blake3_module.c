/*
 * Minimal CPython C extension over the official BLAKE3 C implementation.
 * Optional at import time — pure Python remains the correctness oracle.
 *
 * Vendor tree: omega_hashes/vendor/blake3_c (BLAKE3-team tag 1.5.5).
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include "blake3.h"

static PyObject *py_blake3_digest(PyObject *self, PyObject *args) {
    const char *data;
    Py_ssize_t len;
    if (!PyArg_ParseTuple(args, "y#", &data, &len)) {
        return NULL;
    }
    uint8_t out[BLAKE3_OUT_LEN];
    blake3_hasher hasher;
    blake3_hasher_init(&hasher);
    blake3_hasher_update(&hasher, data, (size_t)len);
    blake3_hasher_finalize(&hasher, out, BLAKE3_OUT_LEN);
    return PyBytes_FromStringAndSize((const char *)out, BLAKE3_OUT_LEN);
}

static PyObject *py_blake3_hex(PyObject *self, PyObject *args) {
    const char *data;
    Py_ssize_t len;
    if (!PyArg_ParseTuple(args, "y#", &data, &len)) {
        return NULL;
    }
    uint8_t out[BLAKE3_OUT_LEN];
    blake3_hasher hasher;
    blake3_hasher_init(&hasher);
    blake3_hasher_update(&hasher, data, (size_t)len);
    blake3_hasher_finalize(&hasher, out, BLAKE3_OUT_LEN);
    static const char *hex = "0123456789abcdef";
    char hexout[BLAKE3_OUT_LEN * 2];
    for (int i = 0; i < BLAKE3_OUT_LEN; i++) {
        hexout[i * 2] = hex[(out[i] >> 4) & 0xF];
        hexout[i * 2 + 1] = hex[out[i] & 0xF];
    }
    return PyUnicode_FromStringAndSize(hexout, BLAKE3_OUT_LEN * 2);
}

typedef struct {
    PyObject_HEAD
    blake3_hasher hasher;
} Blake3HasherObject;

static int Blake3Hasher_init(Blake3HasherObject *self, PyObject *args, PyObject *kw) {
    (void)args;
    (void)kw;
    blake3_hasher_init(&self->hasher);
    return 0;
}

static PyObject *Blake3Hasher_update(Blake3HasherObject *self, PyObject *args) {
    const char *data;
    Py_ssize_t len;
    if (!PyArg_ParseTuple(args, "y#", &data, &len)) {
        return NULL;
    }
    blake3_hasher_update(&self->hasher, data, (size_t)len);
    Py_INCREF(self);
    return (PyObject *)self;
}

static PyObject *Blake3Hasher_digest(Blake3HasherObject *self, PyObject *args) {
    int length = BLAKE3_OUT_LEN;
    if (!PyArg_ParseTuple(args, "|i", &length)) {
        return NULL;
    }
    if (length < 1 || length > 1024) {
        PyErr_SetString(PyExc_ValueError, "digest length out of range");
        return NULL;
    }
    uint8_t out[1024];
    blake3_hasher_finalize(&self->hasher, out, (size_t)length);
    return PyBytes_FromStringAndSize((const char *)out, length);
}

static PyObject *Blake3Hasher_hexdigest(Blake3HasherObject *self, PyObject *args) {
    int length = BLAKE3_OUT_LEN;
    if (!PyArg_ParseTuple(args, "|i", &length)) {
        return NULL;
    }
    if (length < 1 || length > 1024) {
        PyErr_SetString(PyExc_ValueError, "digest length out of range");
        return NULL;
    }
    uint8_t out[1024];
    blake3_hasher_finalize(&self->hasher, out, (size_t)length);
    static const char *hex = "0123456789abcdef";
    char hexout[2048];
    for (int i = 0; i < length; i++) {
        hexout[i * 2] = hex[(out[i] >> 4) & 0xF];
        hexout[i * 2 + 1] = hex[out[i] & 0xF];
    }
    return PyUnicode_FromStringAndSize(hexout, length * 2);
}

static PyMethodDef Blake3Hasher_methods[] = {
    {"update", (PyCFunction)Blake3Hasher_update, METH_VARARGS, "Absorb bytes"},
    {"digest", (PyCFunction)Blake3Hasher_digest, METH_VARARGS, "Finalize to bytes"},
    {"hexdigest", (PyCFunction)Blake3Hasher_hexdigest, METH_VARARGS, "Finalize to hex"},
    {NULL, NULL, 0, NULL}
};

static PyTypeObject Blake3HasherType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "omega_hashes._blake3_c.Blake3Hasher",
    .tp_basicsize = sizeof(Blake3HasherObject),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Incremental official C BLAKE3 hasher",
    .tp_methods = Blake3Hasher_methods,
    .tp_init = (initproc)Blake3Hasher_init,
    .tp_new = PyType_GenericNew,
};

static PyMethodDef module_methods[] = {
    {"blake3_digest", py_blake3_digest, METH_VARARGS, "32-byte BLAKE3 digest"},
    {"blake3_hex", py_blake3_hex, METH_VARARGS, "lowercase hex BLAKE3 digest"},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef moduledef = {
    PyModuleDef_HEAD_INIT,
    .m_name = "omega_hashes._blake3_c",
    .m_doc = "Optional official BLAKE3 C accelerator",
    .m_size = -1,
    .m_methods = module_methods,
};

PyMODINIT_FUNC PyInit__blake3_c(void) {
    PyObject *m = PyModule_Create(&moduledef);
    if (!m) {
        return NULL;
    }
    if (PyType_Ready(&Blake3HasherType) < 0) {
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&Blake3HasherType);
    if (PyModule_AddObject(m, "Blake3Hasher", (PyObject *)&Blake3HasherType) < 0) {
        Py_DECREF(&Blake3HasherType);
        Py_DECREF(m);
        return NULL;
    }
    return m;
}
